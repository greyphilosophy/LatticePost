"""Extract finish_trial's residual checks, hint decisions and byte writes."""
import argparse
from hashlib import sha256

from defensive_invariants import PINS
from source_candidate import FINISH, body
from source_loops import match
from source_recovery import shape, walk
from source_scalars import ROOT, Translator, ast, callee, children, ctype, kind, require

TARGET = ROOT / "proofs" / "HintSource.lean"


class Hints(Translator):
    def cast(self, t, node, how):
        if how == "IntegralCast" and t == "u8" and ctype(node) == "u32":
            return f"({self.expr(node)} % 256)"
        if how == "IntegralCast" and t == "u32" and ctype(node) == "i32":
            if shape(node) in {"Z_BYTES", "OMEGA"}:
                return {"Z_BYTES": "start", "OMEGA": "cap"}[shape(node)]
        return super().cast(t, node, how)

    def expr(self, n):
        if kind(n) == "ArraySubscriptExpr":
            name = shape(n)
            require(name in {"r[i]", "v[i]"} and ctype(n) == "i32", "residual input")
            return name[0]
        if kind(n) == "BinaryOperator" and n["opcode"] == "!=":
            x, y = children(n)
            require(ctype(n) == "i32" and ctype(x) == ctype(y) == "u32", "comparison type")
            return f"(flag (decide ({self.expr(x)} ≠ {self.expr(y)})))"
        if kind(n) == "CallExpr" and callee(children(n)[0]) == "reduce":
            arg = children(n)[1]
            require(ctype(arg) == "i32" and ctype(n) == "u32", "reduce type")
            return f"(reduce {self.expr(arg)})"
        if kind(n) == "CallExpr" and callee(children(n)[0]) == "high":
            arg = children(n)[1]
            require(ctype(arg) == ctype(n) == "u32", "high type")
            return f"(Mode{self.mode}.high {self.expr(arg)})"
        return super().expr(n)


def extract(unit, mode):
    f = body(unit, "finish_trial", "z lo width r v out visits")
    require(shape(f) == FINISH, "unexpected finish_trial control or operands")
    tr = Hints(unit)
    tr.mode = mode
    keys = ["W", "K", "N", "OMEGA", "Z_BYTES", "SUFFIX", "BETA"]
    for decl in unit:
        if kind(decl) == "EnumDecl":
            for item in children(decl):
                if item.get("name") in keys:
                    val, = children(item)
                    require(kind(val) == "ConstantExpr" and ctype(item) == "i32", "enum type")
                    tr.enums[item["name"]] = str(int(val["value"]))
    w, k, n, cap, start, size, _ = [int(tr.enums[key]) for key in keys]
    require(n == 256 and w == k*n and size == start+cap+k, "hint layout")
    tr.enums.update(Z_BYTES="(Int.ofNat start)", OMEGA="(Int.ofNat cap)")
    tr.locals = {}
    for x in walk(f):
        if kind(x) == "VarDecl":
            t = "i32" if x["name"] == "low" else "u32"
            require(ctype(x) == t, "local type " + x["name"])
            tr.locals[x["id"]] = (x["name"], t)

    def init(stmt):
        d, = match(stmt, "DeclStmt")
        v, = match(d, "VarDecl")
        require(ctype(v) == ctype(d), "local initialization")
        return tr.expr(v)

    def reject(stmt):
        left, right = match(stmt, "CompoundAssignOperator", "|=")
        cond, = match(right, "ImplicitCastExpr")
        require(ctype(left) == ctype(right) == "u32" and right["castKind"] == "IntegralCast"
                and ctype(cond) == "i32", "rejection flag")
        return tr.cond(cond)

    _, a, hi, low, adjust, first, second, hint, loop, incr, bad, end = children(
        children(children(f)[4])[-1])
    _, take, store = children(children(loop)[-1])
    left, promote = match(store, "CompoundAssignOperator", "|=")
    require(ctype(left) == "u8" and ctype(promote) == "i32" and
            store["computeLHSType"]["qualType"] == store["computeResultType"]["qualType"] == "int",
            "byte OR promotion")
    byte, = match(promote, "ImplicitCastExpr")
    dst, stop = match(end, "BinaryOperator", "=")
    require(ctype(stop) == ctype(dst) == ctype(byte) == "u8", "hint output bytes")
    x, y = match(incr, "CompoundAssignOperator", "+=")
    require(ctype(x) == ctype(y) == "u32", "weight type")
    l, correction = match(adjust, "CompoundAssignOperator", "-=")
    require(ctype(l) == ctype(correction) == "i32", "low part type")
    shared = f"""def slot (start i j hint weight : Nat) : Nat × Nat :=
  let take := {init(take)}
  ({tr.expr(children(left)[1])}, {tr.expr(byte)})

def advance (weight hint : Nat) := add32 {tr.expr(x)} {tr.expr(y)}

def excess (weight cap : Nat) := {reject(bad)}

def endpoint (start cap i weight : Nat) : Nat × Nat :=
  ({tr.expr(children(dst)[1])}, {tr.expr(stop)})"""
    specific = f"""def layout{mode} : Layout := ⟨{start}, {cap}, {k}⟩

def evaluate{mode} (r v : Int) : Nat × Bool × Bool :=
  let a := {init(a)}
  let hi := {init(hi)}
  let low := {init(low)}
  let low := {tr.expr(l)} - {tr.expr(correction)}
  let hint := {init(hint)}
  (hint, {reject(first)}, {reject(second)})"""
    return shared, specific


def generate(clang):
    for name, pin in PINS.items():
        require(sha256((ROOT/"reference"/name).read_bytes()).hexdigest() == pin, "source pin " + name)
    a, small = extract(ast(clang, 44), 44)
    b, large = extract(ast(clang, 65), 65)
    require(a == b, "different hint operations")
    return f"""import ScalarSource

/- Generated by tests/source_hints.py. Indices are relative to the suffix. -/
namespace LatticePost.Reference.CSource.HintLoop
open CValue

structure Layout where
  start : Nat
  cap : Nat
  rows : Nat

{a}

{small}

{large}

end LatticePost.Reference.CSource.HintLoop
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    text = generate(args.clang)
    if args.write:
        TARGET.write_text(text)
    else:
        require(text == TARGET.read_text(), "stale hint model")
    print("Matched hint generation, guards, weight and byte updates in both C modes.")
