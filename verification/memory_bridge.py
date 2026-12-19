"""Translate a restricted fragment of the WP Typed SMT-LIB prelude to Lean."""
import argparse
from pathlib import Path
from functools import lru_cache
import re

from annotate import ROOT
from source_scalars import require

TARGET = ROOT / "proofs" / "MemorySource.lean"
# Exact function heads and binders. No evaluation of solver text as Lean.
BOUNDS = {f"is_{t}_def": ("x", "Prop") for t in ("uint8", "uint32", "sint32", "uint64")}
ADDRESS = {"null'def": ("", "Addr"), "shift'def": ("p k", "Addr"),
           "included'def": ("p a q b", "Prop"), "separated'def": ("p a q b", "Prop"),
           "valid_rd'def": ("m p n", "Prop"), "valid_rw'def": ("m p n", "Prop"),
           "valid_obj'def": ("m p n", "Prop")}
CHUNK = "is_uint8_chunk'def"
SIG = {**BOUNDS, **ADDRESS, CHUNK: ("m", "Prop"), "havoc_access": ("m0 m1 q p a", "Int")}
RECORD = {"base'def": "(assert (forall ((u Int) (u1 Int)) (= (base (addrqtmk u u1)) u)))",
          "offset'def": "(assert (forall ((u Int) (u1 Int)) (= (offset (addrqtmk u u1)) u1)))",
          "addr_inversion": "(assert (forall ((u addr)) (= u (addrqtmk (base u) (offset u)))))"}
BLOCK = re.compile(r"^;; (" + "|".join(map(re.escape, [*SIG, *RECORD])) +
                   r")\n(.*?)(?=\n\n)", re.M | re.S)
OPS = {"=": "=", "and": "∧", "or": "∨", "=>": "→", "<": "<", "<=": "≤", "+": "+"}
TYPES = {"Int": "Int", "addr": "Addr", "['Array', 'Int', 'Int']": "(Int → Int)",
         "['Array', 'addr', 'Int']": "(Addr → Int)"}


def parse(text):
    stack = [[]]
    for token in re.findall(r"[()]|[^()\s]+", text):
        if token == "(":
            stack.append([])
        elif token == ")":
            require(len(stack) > 1, "Extra closing parenthesis")
            item = stack.pop()
            stack[-1].append(item)
        else:
            stack[-1].append(token)
    require(len(stack) == 1 and len(stack[0]) == 1, "Incomplete or multiple expressions")
    return stack[0][0]


def expression(t, names):
    if isinstance(t, str):
        require(t in names or t == "null" or re.fullmatch("[0-9]+", t), "Unknown term " + t)
        return t
    op, *args = t
    if op == "forall":
        require(args[0] == [["a", "addr"]] and "a" not in names and len(args) == 2, "Binder")
        return "(∀ a : Addr, " + expression(args[1], names + ["a"]) + ")"
    if op == "select":
        require(args[0] in names, "Expected a chunk parameter")
    xs = [expression(a, names) for a in args]
    if op in OPS and len(xs) == 2:
        return f"({xs[0]} {OPS[op]} {xs[1]})"
    if op == "ite" and len(xs) == 3:
        return f"(if {xs[0]} then {xs[1]} else {xs[2]})"
    if op == "select" and len(xs) == 2:
        return f"({xs[0]} {xs[1]})"
    if op == "addrqtmk" and len(xs) == 2:
        return f"⟨{xs[0]}, {xs[1]}⟩"
    if op in ("base", "offset") and len(xs) == 1:
        return f"{xs[0]}.{op}"
    if (op in ("-", "not", "is_uint8") and len(xs) == 1) or (op == "separated" and len(xs) == 4):
        return "(" + {"not": "¬"}.get(op, op) + " " + " ".join(xs) + ")"
    raise ValueError("Unsupported memory operation " + str(op))


@lru_cache(None)
def translate(key, body):
    if key in RECORD:
        require(body == RECORD[key], "Changed address representation")
        return ""
    tag, term = parse(body)
    require(tag == "assert", "Missing memory assertion")
    params = []
    while term[0] == "forall":
        _, binders, term = term
        params.extend(binders)
    if term[0] == "!":
        _, term, trigger, _ = term
        require(trigger == ":pattern", "Unknown annotation")
    eq, lhs, rhs = term
    names, ty = SIG[key]
    names = names.split()
    require(eq == "=" and [x for x, _ in params] == names, "Unexpected definition " + key)
    name = key.removesuffix("'def").removesuffix("_def")
    head = ["select", ["havoc1", "m0", "m1", "p", "a"], "q"] if key == "havoc_access" else (
        [name, *names] if names else name)
    require(lhs == head, "Unexpected head for " + key)
    args = "".join(f" ({x} : {TYPES[str(t)]})" for x, t in params)
    modifier = "noncomputable " if key == "havoc_access" else ""
    return f"{modifier}def {name}{args} : {ty} :=\n  {expression(rhs, names)}\n"


def definitions(text, *, address_only=False):
    result = {}
    for key, body in BLOCK.findall(text):
        # Only the direct integer-array instance. The polymorphic encoding
        # and its coercions have no interpretation in this module.
        if key == "havoc_access" and "(havoc1 " not in body:
            continue
        require(key not in result, "Repeated definition " + key)
        result[key] = translate(key, " ".join(body.split()))
    expected = set() if address_only else set(BOUNDS)
    if "(declare-sort addr 0)" in text:
        expected.update([*ADDRESS, *RECORD])
    if "(declare-fun is_uint8_chunk " in text:
        expected.add(CHUNK)
    if "(declare-fun havoc1 " in text:
        expected.add("havoc_access")
    require(result.keys() == expected, "Missing or unexpected definitions " + str(result.keys() ^ expected))
    return result


def collect(paths):
    common = {}
    for path in paths:
        for key, definition in definitions(path.read_text()).items():
            require(common.setdefault(key, definition) == definition, f"Changed {key} in {path}")
    require(common.keys() == set(SIG) | set(RECORD), "Incomplete memory prelude")
    return common


def generate(common):
    return """-- Generated by verification/memory_bridge.py from the WP Typed tasks.
namespace LatticePost.Reference.CSource.Typed

structure Addr where
  base : Int
  offset : Int
  deriving DecidableEq

open scoped Classical

""" + "\n".join(common[key] for key in SIG) + """
end LatticePost.Reference.CSource.Typed
"""


def check(root, write=False):
    def extract(mode):
        return collect(root.glob(f"*-{mode}/tasks/typed/*.why"))

    small = extract(44)
    require(small == extract(65), "Different Typed memory models")
    source = generate(small)
    if write:
        TARGET.write_text(source)
    else:
        require(source == TARGET.read_text(), "Stale MemorySource.lean")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reports", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    check(args.reports, args.write)
