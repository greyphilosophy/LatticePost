"""Extract the field reader and the expressions and guards of sample.

The shape checks are deliberately narrow. The semantics of pointer movement,
zero initialization and iteration still require a manual correspondence.
"""
import argparse
import sys

sys.dont_write_bytecode = True
from source_scalars import ROOT, Translator, ast, callee, children, ctype, kind, require

TARGET = ROOT / "proofs" / "LoopSource.lean"


def match(n, tag, op=None):
    require(kind(n) == tag and (op is None or n.get("opcode") == op),
            f"Expected {tag} {op}, got {kind(n)} {n.get('opcode')}")
    return children(n)


def named(n, tag, name):
    require(kind(n) == tag and n.get("name") == name, "Expected " + name)


def pointer(n, spelling):
    require(n["type"]["qualType"] == spelling, "Unexpected pointer type")


def ref(n, decl, load=False):
    if load:
        require(n.get("castKind") == "LValueToRValue", "Expected read")
        n, = match(n, "ImplicitCastExpr")
    require(kind(n) == "DeclRefExpr" and n["referencedDecl"]["id"] == decl["id"],
            "Expected reference to " + decl["name"])


def emit(name, args, expr, result="Nat"):
    return f"def {name} ({args} : Nat) : {result} :=\n  {expr}"


class Loops(Translator):
    def expr(self, n):
        k, cs = kind(n), children(n)
        if k == "ImplicitCastExpr" and n["castKind"] == "IntegralCast" and ctype(n) == "u32":
            arg, = cs
            if kind(arg) == "DeclRefExpr" and self.parameter(arg) in {"Z", "WORDS"}:
                return {"Z": "z", "WORDS": "words"}[self.parameter(arg)]
            if kind(arg) == "BinaryOperator" and arg["opcode"] == "-" and ctype(arg) == "i32":
                words, z = children(arg)
                require(self.parameter(words) == "WORDS" and self.parameter(z) == "Z",
                        "Expected WORDS-Z")
                return "extra"
        if k == "BinaryOperator" and n["opcode"] in {"<<", ">>", "|"}:
            op = n["opcode"]
            x, y = cs
            require(ctype(n) == ctype(x) and ctype(x) in {"u32", "u64"}, "Word operation")
            if op == "|":
                require(ctype(x) == ctype(y), "Mixed OR")
            else:
                require(ctype(y) in {"i32", "u32"}, "Shift type")
            # Left shifts are mathematical shifts. Prove each fits separately.
            operator = {"<<": "<<<", ">>": ">>>", "|": "|||"}[op]
            return f"({self.expr(x)} {operator} {self.expr(y)})"
        if k == "ArraySubscriptExpr":
            p, i = cs
            ref(p, self.p, True)
            require(ctype(n) == "u8" and kind(i) == "IntegerLiteral" and
                    int(i["value"]) in range(4), "Unexpected byte access")
            return f"(read (base + {self.expr(i)}))"
        if k == "CallExpr":
            target, *args = cs
            require(callee(target) == "residue" and [ctype(a) for a in args] == ["u32"] * 3
                    and ctype(n) == "u32", "Expected residue")
            return "(residue " + " ".join(self.expr(a) for a in args) + ")"
        return super().expr(n)

    def parameter(self, node):
        r = node.get("referencedDecl", {})
        if r.get("kind") == "EnumConstantDecl" and ctype(node) == "i32":
            return r["name"]
        return None

    def function(self, name, names):
        f, = [d for d in self.unit if kind(d) == "FunctionDecl" and d.get("name") == name
              and children(d) and kind(children(d)[-1]) == "CompoundStmt"]
        *args, body = children(f)
        require(f["type"]["qualType"].startswith("uint32_t (") and not f.get("variadic")
                and all(kind(a) == "ParmVarDecl" for a in args)
                and [a["name"] for a in args] == names.split(), "Unexpected signature")
        self.locals = {}
        for a in args:
            if a["name"] in {"bytes", "p"}:
                pointer(a, "const uint8_t *")
            elif a["name"] == "out":
                pointer(a, "uint32_t *")
            else:
                require(ctype(a) == "u32", "Expected uint32_t")
                self.locals[a["id"]] = (a["name"], "u32")
        return args, children(body)

    def var(self, stmt, name, t="u32"):
        d, = match(stmt, "DeclStmt")
        named(d, "VarDecl", name)
        v, = children(d)
        require("storageClass" not in d, "Unexpected local storage")
        if t == "ptr":
            pointer(d, "const uint8_t *")
            return d, v
        require(ctype(d) == ctype(v) == t, "Unexpected variable type")
        init = self.expr(v)
        self.locals[d["id"]] = (name, t)
        return d, init

    def field(self):
        args, stmts = self.function("field", "p i bits")
        self.p = args[0]
        off, move, skip, v, b, c, ret = stmts
        _, product = self.var(off, "off")
        ptr, distance = match(move, "CompoundAssignOperator", "+=")
        ref(ptr, self.p)
        require(ctype(distance) == "u32", "Unexpected pointer increment")
        advance = self.expr(distance)
        _, start = self.var(skip, "skip")
        val, low = self.var(v, "v")
        rows = ["def fieldRead (read : Nat → Nat) (i bits : Nat) : Nat :=",
                f"  let off := {product}", f"  let base := {advance}",
                f"  let skip := {start}", f"  let v := {low}"]
        for branch in (b, c):
            cond, assignment = match(branch, "IfStmt")
            lhs, rhs = match(assignment, "CompoundAssignOperator", "|=")
            ref(lhs, val)
            require(ctype(rhs) == "u32", "Unexpected byte load")
            rows.append(f"  let v := if {self.cond(cond)} then v ||| {self.expr(rhs)} else v")
        result, = match(ret, "ReturnStmt")
        require(ctype(result) == "u32", "Unexpected return type")
        rows.append("  " + self.expr(result))
        return "\n".join(rows)

    def clear(self, call, out):
        fn, ptr, byte, size = match(call, "CallExpr")
        require(callee(fn) == "memset" and ptr.get("castKind") == "BitCast" and
                kind(byte) == "IntegerLiteral" and byte["value"] == "0", "Expected clearing")
        p, = match(ptr, "ImplicitCastExpr")
        ref(p, out, True)
        count, width = match(size, "BinaryOperator", "*")
        z, = match(count, "ImplicitCastExpr")
        require(self.parameter(z) == "Z" and count["castKind"] == "IntegralCast"
                and ctype(count) == ctype(width) == ctype(size) == "u64"
                and width.get("name") == "sizeof", "Unexpected clearing size")
        deref, = match(width, "UnaryExprOrTypeTraitExpr")
        v, = match(deref, "UnaryOperator", "*")
        ref(v, out, True)
        require(ctype(deref) == "u32", "Unexpected element type")

    def loop(self, stmt, index, start):
        init, missing, test, step, body = match(stmt, "ForStmt")
        d, value = self.var(init, index)
        require(missing == {} and value == start, "Unexpected loop start")
        target, = match(step, "UnaryOperator", "++")
        ref(target, d)
        return self.cond(test), body

    def sample(self):
        args, stmts = self.function("sample", "bytes s out")
        buf, _, out = args
        inv, cut, zero, clear, outer, ret = stmts
        _, inv_expr = self.var(inv, "reciprocal")
        _, cutoff = self.var(cut, "cut", "u64")
        skipped, init = self.var(zero, "skipped")
        require(init == "0", "Initial skipped count")
        self.clear(clear, out)
        outer_test, body = self.loop(outer, "i", "0")
        p, x, take, value, first, inner, change = match(body, "CompoundStmt")
        self.p, move = self.var(p, "p", "ptr")
        src, offset = match(move, "BinaryOperator", "+")
        ref(src, buf, True)
        require(ctype(offset) == "u32", "Unexpected input offset type")
        base = self.expr(offset)
        _, word = self.var(x, "x")
        _, active = self.var(take, "take")
        _, val = self.var(value, "value")
        _, begin = self.var(first, "first")
        inner_test, write = self.loop(inner, "j", "first")
        cell, mask = match(write, "CompoundAssignOperator", "|=")
        dst, addr = match(cell, "ArraySubscriptExpr")
        ref(dst, out, True)
        dest, delta = match(change, "CompoundAssignOperator", "+=")
        ref(dest, skipped)
        result, = match(ret, "ReturnStmt")
        require(all(ctype(n) == "u32" for n in (cell, addr, mask, delta, result)),
                "Unexpected store or return type")
        return [emit("inverse", "s", inv_expr), emit("cutoff", "reciprocal s", cutoff),
                emit("outerGuard", "words i", outer_test, "Bool"),
                "def loadWord (read : Nat → Nat) (i : Nat) : Nat :=\n"
                f"  let base := {base}\n  {word}",
                emit("choose", "x cut", active), emit("offset", "x s reciprocal", val),
                emit("beginAt", "z i", begin), emit("innerGuard", "extra i j", inner_test, "Bool"),
                emit("address", "i j", self.expr(addr)),
                emit("masked", "value take skipped j", self.expr(mask)),
                emit("bump", "skipped take", f"add32 skipped {self.expr(delta)}"),
                emit("done", "skipped extra", self.expr(result))]


def generate(clang):
    pieces = {}
    for mode in (44, 65):
        tr = Loops(ast(clang, mode))
        z = int(tr.enums["Z"])
        words = int(tr.enums["WORDS"])
        require(z == {44: 1024, 65: 1280}[mode] and words == z + 45, "Unexpected array sizes")
        pieces[mode] = [tr.field()] + tr.sample()
    require(pieces[44] == pieces[65], "Loop bodies differ")
    return "\n\n".join(["import ScalarSource",
        "/- Generated by tests/source_loops.py. Iteration and memory are modeled separately. -/",
        "namespace LatticePost.Reference.CSource\nopen CValue", *pieces[44],
        "end LatticePost.Reference.CSource\n"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--write", action="store_true")
    opts = parser.parse_args()
    source = generate(opts.clang).encode()
    if opts.write:
        TARGET.write_bytes(source)
    require(TARGET.read_bytes() == source, "LoopSource.lean differs from C. Review before --write.")
    print("Checked the field and sample shapes and expressions in both C modes.")
