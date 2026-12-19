"""Regenerate the restricted scalar model from the two C11 translation units.

The default is a read-only comparison with the committed Lean file.
Run with --write only when reviewing a source or model change.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "proofs" / "ScalarSource.lean"
TYPES = {"unsigned char": "u8", "unsigned short": "u16", "int": "i32",
         "unsigned int": "u32", "unsigned long": "u64", "unsigned long long": "u64"}
FUNCTIONS = {
    "subtract_q": ("u32", {"a": "u32"}),
    "reduce": ("u32", {"x": "i32"}),
    "high": ("u32", {"x": "u32"}),
    "radix": ("u32", {"tag": "u8"}),
    "lp_bytes": ("u64", {"tag": "u8"}),
    "width": ("i32", {"tag": "u8"}),
    "center": ("i32", {"a": "u32"}),
    "mul": ("u32", {"a": "u32", "b": "u32"}),
    "residue": ("u32", {"word": "u32", "s": "u32", "reciprocal": "u32"}),
}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def children(n):
    return n.get("inner", [])


def kind(n):
    return n["kind"]


def ctype(n):
    t = n["type"]
    raw = t.get("desugaredQualType", t["qualType"]).removeprefix("const ")
    return TYPES[raw]


def lean(t):
    return "Int" if t == "i32" else "Nat"


def ast(clang, mode):
    # Lean's bundled clang can lack resource headers. Use the system
    # C compiler's include directory only when stddef.h is absent.
    cc = [clang, "-std=c11", "-DLP_ML_DSA=" + str(mode)]
    resource = Path(subprocess.check_output([clang, "-print-resource-dir"], text=True).strip())
    if not (resource / "include/stddef.h").exists():
        headers = subprocess.check_output(["cc", "-print-file-name=include"], text=True).strip()
        require(Path(headers).is_absolute(), "Missing C headers")
        cc += ["-isystem", headers]
    source = """#include "latticepost.c"
_Static_assert(CHAR_BIT == 8 && sizeof(short) == 2 && sizeof(int) == 4 &&
               sizeof(long) == 8 && sizeof(long long) == 8 && sizeof(size_t) == 8,
               "Expected LP64 integer sizes");
"""
    data = subprocess.check_output(cc + ["-Xclang", "-ast-dump=json", "-fsyntax-only",
                                         "-x", "c", "-"], cwd=ROOT / "reference",
                                   input=source.encode())
    return children(json.loads(data))


def callee(n):
    require(kind(n) == "ImplicitCastExpr" and n["castKind"] == "FunctionToPointerDecay",
            "Indirect call")
    ref, = children(n)
    require(kind(ref) == "DeclRefExpr" and ref["referencedDecl"]["kind"] == "FunctionDecl",
            "Expected a direct function reference")
    return ref["referencedDecl"]["name"]


def num(expr):
    return str(int(expr["value"]))


class Translator:
    def __init__(self, unit):
        self.unit = unit
        self.enums = {}
        for d in unit:
            if kind(d) == "EnumDecl":
                for item in children(d):
                    if item.get("name") in {"Q", "GAMMA", "MAX_Z", "ALPHA", "HIGH_DIGITS",
                                             "Z", "WORDS", "N"}:
                        val, = children(item)
                        require(kind(val) == "ConstantExpr" and ctype(item) == "i32",
                                "Nonconstant parameter")
                        self.enums[item["name"]] = num(val)

    def cond(self, n):
        cs = children(n)
        if kind(n) == "ParenExpr":
            return self.cond(cs[0])
        if kind(n) == "UnaryOperator" and n["opcode"] == "!":
            return "(!" + self.cond(cs[0]) + ")"
        if kind(n) == "BinaryOperator":
            op = n["opcode"]
            x, y = cs
            if op in {"&&", "||"}:
                return f"({self.cond(x)} {op} {self.cond(y)})"
            if op in {"==", ">", ">=", "<", "<="}:
                require(ctype(x) == ctype(y) and ctype(n) == "i32", "Comparison conversion")
                sign = {"==": "=", ">=": "≥", "<=": "≤"}.get(op, op)
                return f"(decide ({self.expr(x)} {sign} {self.expr(y)}))"
        return f"(decide ({self.expr(n)} ≠ 0))"

    def cast(self, t, node, how):
        src = ctype(node)
        val = self.expr(node)
        if how in {"NoOp", "LValueToRValue"}:
            require(src == t, "Unexpected type change")
            return val
        require(how == "IntegralCast", "Unsupported cast " + how)
        if val.isdecimal():
            limit = {"u8": 256, "u16": 65536, "u32": 2**32, "u64": 2**64, "i32": 2**31}
            require(0 <= int(val) < limit[t], "Literal narrowing")
            return val
        if t == "i32" and src in {"u8", "u16", "u32"}:
            return f"(Int.ofNat {val})"
        if t == "u32" and src == "i32":
            return f"(u32 {val})"
        if t == "u32" and src == "u64":
            return f"(narrow {val})"
        require((src, t) in {("u8", "u32"), ("u16", "u64"), ("u32", "u64")},
                f"Unsupported conversion {src} to {t}")
        return val

    def expr(self, n):
        k, t, cs = kind(n), ctype(n), children(n)
        if k == "IntegerLiteral":
            return num(n)
        if k == "DeclRefExpr":
            ref = n["referencedDecl"]
            name = ref["name"]
            if ref["kind"] == "EnumConstantDecl":
                return self.enums[name]
            require(self.locals.get(ref["id"]) == (name, t), "Unbound reference " + name)
            return name
        if k == "ParenExpr":
            return self.expr(cs[0])
        if k in {"ImplicitCastExpr", "CStyleCastExpr"}:
            return self.cast(t, cs[0], n["castKind"])
        if k == "ConditionalOperator":
            c, x, y = cs
            require(ctype(x) == ctype(y) == t, "Conditional type")
            return f"(if {self.cond(c)} then {self.expr(x)} else {self.expr(y)})"
        if k == "CallExpr":
            name = callee(cs[0])
            require(name in {"subtract_q", "radix"} and len(cs) == 2, "Unsupported call")
            result, args = FUNCTIONS[name]
            require(t == result and [ctype(cs[1])] == list(args.values()), "Bad call type")
            return f"({name} {self.expr(cs[1])})"
        if k == "ArraySubscriptExpr":
            obj, idx = cs
            ref, = children(obj)
            require(obj.get("castKind") == "ArrayToPointerDecay" and
                    ref["referencedDecl"]["id"] == self.array and t == "u16" and
                    ctype(idx) == "u32", "Expected capacity table access")
            return f"(bytes.getD {self.expr(idx)} 0)"
        if k == "BinaryOperator":
            op = n["opcode"]
            x, y = cs
            if op in {"==", ">", ">=", "<", "<="}:
                return f"(flag {self.cond(n)})"
            a, b = self.expr(x), self.expr(y)
            if op == ">>":
                require(t == ctype(x) and t in {"u32", "u64"} and b.isdecimal()
                        and int(b) < int(t[1:]), "Invalid shift")
                return f"({a} >>> {b})"
            require(t == ctype(x) == ctype(y), "Mixed operands")
            fn = {("u32", "+"): "add32", ("u32", "-"): "sub32", ("u32", "*"): "mul32",
                  ("u64", "*"): "mul64", ("i32", "/"): "Int.tdiv"}.get((t, op))
            if fn:
                return f"({fn} {a} {b})"
            if t == "i32" and op in {"+", "-", "*"}:
                return f"({a} {op} {b})"
            if t in {"u32", "u64"} and op in {"/", "%", "&"}:
                return f"({a} {'&&&' if op == '&' else op} {b})"
        raise ValueError("Unsupported expression " + k)

    def definition(self, name, mode):
        spelling = "lp44_bytes" if mode == 44 and name == "lp_bytes" else name
        f, = [d for d in self.unit if kind(d) == "FunctionDecl" and
              d.get("name") == spelling and children(d) and
              kind(children(d)[-1]) == "CompoundStmt"]
        *args, body = children(f)
        ret, expected = FUNCTIONS[name]
        returns = {"uint32_t": "u32", "unsigned int": "u32", "int32_t": "i32", "size_t": "u64"}
        require(returns[f["type"]["qualType"].split(" (")[0]] == ret and
                all(kind(a) == "ParmVarDecl" for a in args) and not f.get("variadic") and
                [(a["name"], ctype(a)) for a in args] == list(expected.items()),
                "Function signature changed " + name)
        self.locals = {a["id"]: (a["name"], ctype(a)) for a in args}
        self.array = None
        params = "".join(f" ({a} : {lean(t)})" for a, t in expected.items())
        rows = [f"def {name}{params} : {lean(ret)} :="]

        def result(stmt):
            require(kind(stmt) == "ReturnStmt", "Expected return")
            val, = children(stmt)
            require(ctype(val) == ret, "Unexpected return type")
            return self.expr(val)

        *prefix, final = children(body)
        for stmt in prefix:
            if kind(stmt) == "DeclStmt":
                decl, = children(stmt)
                ident = decl["name"]
                require(kind(decl) == "VarDecl" and re.fullmatch("[a-z]+", ident)
                        and ident not in {v[0] for v in self.locals.values()},
                        "Unsupported local declaration")
                init, = children(decl)
                if ident == "bytes":
                    require(name == "lp_bytes" and not self.array and
                            decl["type"]["qualType"] == "const uint16_t[34]" and
                            kind(init) == "InitListExpr" and len(children(init)) == 34 and
                            all(ctype(v) == "u16" for v in children(init)), "Capacity table")
                    self.array = decl["id"]
                    values = ", ".join(self.expr(v) for v in children(init))
                    rows.append("  let bytes : List Nat :=\n    [" + values + "]")
                else:
                    require(ctype(decl) == ctype(init) and "storageClass" not in decl,
                            "Unexpected local type")
                    rows.append(f"  let {ident} := {self.expr(init)}")
                    self.locals[decl["id"]] = (ident, ctype(decl))
            elif kind(stmt) == "IfStmt":
                cond, branch = children(stmt)
                rows.append(f"  if {self.cond(cond)} then {result(branch)} else")
            else:
                raise ValueError("Unsupported statement " + kind(stmt))
        rows.append("  " + result(final))
        return "\n".join(rows)


def generate(clang):
    defs = {}
    for mode in (44, 65):
        tr = Translator(ast(clang, mode))
        defs[mode] = {n: tr.definition(n, mode) for n in FUNCTIONS}
    rows = ["import ScalarModel", "/- Generated by tests/source_scalars.py from the C11 reference. -/",
            "namespace LatticePost.Reference.CSource\nopen CValue"]
    for name in ("subtract_q", "reduce", "radix", "center", "mul", "residue"):
        require(defs[44][name] == defs[65][name], "Different definitions of " + name)
        rows.append(defs[44][name])
    for mode in (44, 65):
        rows.append(f"namespace Mode{mode}")
        rows.extend(defs[mode][name] for name in ("lp_bytes", "width", "high"))
        rows.append(f"end Mode{mode}")
    rows.append("end LatticePost.Reference.CSource\n")
    return "\n\n".join(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--write", action="store_true")
    opts = parser.parse_args()
    source = generate(opts.clang).encode()
    if opts.write:
        TARGET.write_bytes(source)
    require(TARGET.read_bytes() == source, "ScalarSource.lean differs from C. Review before --write.")
    print("Checked nine scalar definitions in each of the 44 and 65 translation units.")
