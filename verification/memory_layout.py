"""Cross-check the native ABI and WP Typed cell layout of the pinned C structs."""
import argparse
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from annotate import ROOT, prepare
from memory_bridge import ADDRESS, TARGET as PRELUDE, definitions, parse
from source_scalars import require
from wp import check_task

TARGET = ROOT / "proofs" / "MemoryLayout.lean"
FIELDS = {"lp_signer": "left pk tr root a s1 s2 t0".split(),
          "work": "prefix hash lo trial.random trial.stream trial.sig trial.offsets trial.visits "
                  "trial.z trial.r trial.v trial.y trial.w trial.c trial.tmp".split()}


def ident(owner, field):
    return ("key_" if owner == "lp_signer" else "work_") + field.split(".")[-1]


def sizes():
    yield from ("sizeof(uint8_t)", "sizeof(uint32_t)", "sizeof(int32_t)", "sizeof(uint64_t)",
                "sizeof(poly)", "__builtin_offsetof(poly,x)")
    for owner, fields in FIELDS.items():
        yield f"sizeof({owner})"
        for field in fields:
            yield f"__builtin_offsetof({owner},{field})"
            yield f"sizeof((({owner}*)0)->{field})"


def native(tmp, mode, cc):
    # No operational code is called. The translation unit supplies the real
    # definitions, including anonymous structs and any internal padding.
    main = '#include "latticepost.c"\n#include <stdio.h>\nint main(void) {\n'
    for expr in sizes():
        main += f'    printf("%zu\\n", {expr});\n'
    main += "    return 0;\n}\n"
    binary = tmp / "layout"
    subprocess.run([cc, "-std=c11", "-O2", f"-DLP_ML_DSA={mode}", "-I", ROOT / "reference",
                    "-x", "c", "-", "-lcrypto", "-o", binary], input=main, text=True, check=True)
    result = list(map(int, subprocess.check_output([binary]).split()))
    require(len(result) == len(list(sizes())), "Incomplete ABI report")
    require(result[:6] == [1, 4, 4, 8, 1024, 0], "Unexpected scalar or poly layout")
    return result


def run_wp(tmp, mode, functions, export):
    report = tmp / "proofs.json"
    cmd = ["frama-c", "-c11", "-machdep", "x86_64",
           f"-cpp-extra-args=-I{tmp / 'include'} -DLP_ML_DSA={mode}",
           "-wp", "-wp-model", "Typed", "-wp-rte", "-wp-fct", ",".join(functions),
           "-wp-report-json", report, tmp / "latticepost.c"]
    if export:
        cmd += ["-wp-no-simpl", "-wp-prover", "z3", "-wp-cache", "offline",
                "-wp-cache-dir", tmp / "empty", "-wp-out", tmp / "out"]
    else:
        cmd += ["-wp-prover", "qed"]
    result = subprocess.run(cmd, capture_output=True, text=True)
    require(result.returncode == 0 and report.exists(), (result.stdout + result.stderr)[-1500:])
    proof = json.loads(report.read_text())
    require(set(proof["wp:functions"]) == set(functions), "Wrong probe inventory")
    return proof["wp:global"]["wp:main"]


def typed_span(text):
    """Read just the one-variable validity implication for one named member."""
    formulas = definitions(text, address_only=True)
    require(ADDRESS.keys() <= formulas.keys(), "Missing probe definitions")
    source = PRELUDE.read_text()
    for key in ADDRESS:
        require(formulas[key] in source, "Changed pointer definitions in probe")
    _, goal = text.split(";; Goal wp_goal\n")
    return parse_goal(goal)


def parse_goal(goal):
    """Require the whole object and the field to share one table and base."""
    require(goal.rstrip().endswith("(check-sat)"), "Unexpected probe trailer")
    item = parse(goal.rstrip().removesuffix("(check-sat)"))
    require(len(item) == 2 and item[0] == "assert" and len(item[1]) == 2 and
            item[1][0] == "not" and len(item[1][1]) == 3 and
            item[1][1][:2] == ["forall", [["t", ["Array", "Int", "Int"]], ["a", "addr"]]],
            "Unexpected probe binders")
    term = item[1][1][2]
    for h in (["<=", ["region", ["base", "a"]], "0"], ["linked", "t"]):
        require(term[:2] == ["=>", h] and len(term) == 3, "Unexpected layout assumption")
        term = term[2]
    arrow, whole, field = term
    require(arrow == "=>" and whole[:3] == ["valid_rw", "t", "a"]
            and field[:2] == ["valid_rw", "t"] and len(field) == len(whole) == 4,
            "Expected object and field validity")
    pos, count = field[2:]
    offset = 0
    while isinstance(pos, list):
        op, pos, delta = pos
        require(op == "shift" and delta.isdecimal(), "Expected a constant cell offset")
        offset += int(delta)
    require(pos == "a" and count.isdecimal() and whole[3].isdecimal(), "Invalid cell range")
    return int(whole[3]), offset, int(count)


def measure(tmp, mode, cc):
    prepare(tmp)
    abi = native(tmp, mode, cc)
    src = tmp / "latticepost.c"
    code = src.read_text()
    checks = ["\n/*@ assigns \\nothing; */\nvoid native_layout(void) {"]
    for j, (expr, expected) in enumerate(zip(sizes(), abi)):
        checks += [f"    size_t v{j} = {expr};", f"    /*@ assert v{j} == {expected}; */"]
    src.write_text(code + "\n".join(checks) + "\n}\n")
    summary = run_wp(tmp, mode, ["native_layout"], False)
    require(summary["total"] == len(abi) + 1 and summary["total"] == summary.get("valid"),
            "Frama-C and native compiler disagree about ABI")

    probes = {}
    for owner, fields in FIELDS.items():
        for field in fields:
            name = "measure_" + ident(owner, field)
            probes[name] = (f"\n/*@ requires \\valid(x); assigns \\nothing;\n"
                            f"    ensures \\valid(&x->{field}); */\n"
                            f"void {name}({owner} *x) {{}}\n")
    src.write_text(code + "".join(probes.values()))
    summary = run_wp(tmp, mode, probes, True)
    tasks = list((tmp / "out").rglob("*.why"))
    require(len(tasks) == len(probes) == summary["total"] - summary.get("valid", 0),
            "Unexpected number of exported layout obligations")
    rows, objects = {}, {}
    data = iter(abi[6:])
    for owner, fields in FIELDS.items():
        size = next(data)
        for field in fields:
            label = ident(owner, field)
            task, = [p for p in tasks if p.name.startswith("measure_" + label + "_ensures_Why3_")]
            require(check_task((task, 15)) is not None, f"Unproved layout for {label}")
            cells, start, count = typed_span(task.read_text())
            require(objects.setdefault(owner, (cells, size)) == (cells, size), "Object size changed")
            offset, length = next(data), next(data)
            require(count > 0 and length % count == 0, "Heterogeneous field " + label)
            rows[label] = (start, count, offset, length // count)
    return objects, rows


def generate(cc):
    with TemporaryDirectory() as temp:
        small, large = [measure(Path(temp) / str(m), m, cc) for m in (44, 65)]
    lines = ["import RecoveryLayout", "",
             "-- Generated from C offsets and WP validity goals by verification/memory_layout.py.",
             "namespace LatticePost.Reference.CSource.Typed", "open Recovery (Mode)", "",
             "structure Span where", "  cell : Nat", "  count : Nat", "  offset : Nat",
             "  stride : Nat", "", "inductive Member"]
    for owner, fields in FIELDS.items():
        lines.append("  | " + " | ".join(ident(owner, f) for f in fields))
    lines += ["  deriving DecidableEq", "", "def isKey : Member → Bool"]
    keys = ["." + ident("lp_signer", f) for f in FIELDS["lp_signer"]]
    lines += ["  | " + " | ".join(keys) + " => true", "  | _ => false"]
    for owner, name in [("lp_signer", "key"), ("work", "work")]:
        for index, suffix in enumerate(("Cells", "Bytes")):
            lines += ["", f"def {name}{suffix} : Mode → Nat",
                      f"  | .small => {small[0][owner][index]}",
                      f"  | .large => {large[0][owner][index]}"]
    lines += ["", "def member : Mode → Member → Span"]
    for mode, (_, rows) in [("small", small), ("large", large)]:
        for name, values in rows.items():
            lines.append(f"  | .{mode}, .{name} => ⟨" + ", ".join(map(str, values)) + "⟩")
    return "\n".join(lines + ["", "end LatticePost.Reference.CSource.Typed", ""])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    text = generate(args.cc)
    if args.write:
        TARGET.write_text(text)
    else:
        require(TARGET.read_text() == text, "Stale MemoryLayout.lean")
    print("Native and Frama-C ABI checks agree for both modes. Verified 46 WP Typed member ranges.")
