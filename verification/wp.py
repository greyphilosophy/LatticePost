"""Prove source obligations with WP/Qed and offline Why3 SMT-LIB tasks."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import tempfile

from annotate import prepare

GROUPS = {
    "provider": ("frame", "xof", "expand_matrix"),
    "recovery": ("lp_recover",),
    "encode": ("encode",),
    "transforms": ("roots", "ntt", "inverse"),
    "products": ("dot", "product"),
    "decode": ("decode",),
    "scans": ("sample", "challenge"),
    "packing": ("put_field",),
    "finish": ("finish_trial",),
    "lifetime": ("lp_new", "lp_free"),
    "keys": ("expand_key",),
    "attempt": ("attempt",),
    "sign": ("lp_sign",),
    "math": ("mul", "center", "subtract_q", "reduce", "high", "residue"),
    "layout": ("radix", "lp_bytes", "width", "field"),
}


CONVERSIONS = {"put_field", "finish_trial", "width", "encode", "field", "decode",
               "frame", "lp_recover", "center", "dot", "expand_matrix", "expand_key",
               "lp_new", "sample", "challenge", "attempt", "lp_sign"}


def check_task(args):
    path, timeout = args
    header, task = path.read_bytes().split(b"\n", 1)
    if (not re.fullmatch(rb"\(\* WP Task for Prover Z3,[0-9.]+ \*\)", header)
            or task.count(b"(check-sat)") != 1
            or not task.rstrip().endswith(b"(check-sat)")):
        raise ValueError(f"Unexpected Why3 output format in {path}")
    with path.with_suffix(".log").open("wb") as log:
        settings = ["smt.auto_config=false", "smt.random_seed=42"]
        if path.name.startswith("ntt_loop_invariant"):
            settings.insert(0, "smt.qi.eager_threshold=100")
        solvers = [["z3", "-smt2", "-in", setting, f"-T:{timeout}"] for setting in settings]
        other = ["cvc4", "--lang", "smt2", f"--tlimit={timeout*1000}"]
        # Array and quantifier reasoning is considerably faster in CVC4
        # for the nested coefficient invariants.
        if path.name.startswith(("lp44_sign_assert_", "lp_sign_assert_")):
            other.append("--inst-when=full")
        first = ("lp44_sign", "lp_sign", "attempt_loop_invariant",
                 "expand_key_loop_invariant", "encode_loop_invariant")
        solvers.insert(0 if path.name.startswith(first) else 1, other)
        for command in solvers:
            log.write((" ".join(command) + "\n").encode())
            try:
                result = subprocess.run(command, input=task, capture_output=True, timeout=timeout+3)
            except subprocess.TimeoutExpired:
                log.write(b"timeout\n")
                continue
            log.write(result.stdout + result.stderr)
            answer = result.stdout.strip()
            if result.returncode == 0 and answer == b"unsat":
                return command[0]
            if answer not in {b"timeout", b"unknown"} and b"timeout" not in result.stderr.lower():
                raise RuntimeError(f"Unexpected response for {path}: {answer[:160]!r}")
    return None


def check_coverage(transcript, names):
    annotated = set(re.findall(r"^\[rte:annot\] annotating function (\w+)$", transcript, re.M))
    if annotated != names:
        raise RuntimeError(f"Unexpected RTE coverage {names ^ annotated}")
    accepted = ("operand of bitwise operator is a logical relation",
                "Memory model hypotheses for function ",
                "No 'assigns' specification for function 'lp_new'.",
                "No 'assigns' specification for function 'lp44_new'.",
                "No 'assigns' specification for function 'lp_sign'.",
                "No 'assigns' specification for function 'lp44_sign'.")
    for warning in re.findall(r"Warning:[ \t]*\n([^\n]+)", transcript):
        if not warning.strip().startswith(accepted):
            raise RuntimeError("Unreviewed WP warning " + warning.strip())


def verify(out, mode, names, timeout, jobs, conversions=False):
    out.mkdir()
    prepare(out)
    names = {s.replace("lp_", "lp44_") if mode == 44 else s for s in names}
    cache = out / "empty"
    cache.mkdir()
    dest = out / "tasks"
    dest.mkdir()
    report = out / "report.json"
    flags = " -DLP_WORD_REDUCE" if "subtract_q" in names else ""
    if "finish_trial" in names and not conversions:
        # Use the existing neg_cast fact for signed differences in the response guards.
        flags += " -DLP_BYTE_MASK -DLP_WORD_REDUCE"
    if "residue" in names or "sample" in names:
        flags += " -DLP_WORD_SAMPLE"
    if "attempt" not in names and not any(n.endswith("_sign") for n in names):
        flags += " -DLP_LOW_BITS"
    cmd = ["frama-c", "-c11", "-machdep", "x86_64",
           f"-cpp-extra-args=-I{out / 'include'} -DLP_ML_DSA={mode}{flags}",
           "-wp", "-wp-rte", "-wp-model", "Typed", "-wp-cache", "offline",
           "-wp-cache-dir", str(cache), "-wp-out", str(dest), "-wp-prover", "z3",
           "-wp-fct", ",".join(sorted(names)), "-wp-report-json", str(report),
           str(out / "latticepost.c")]
    if conversions:
        cmd += ["-warn-invalid-pointer", "-warn-signed-downcast",
                "-wp-prop", "pointer_value,signed_downcast"]
    elif any(n.endswith(("_sign", "_recover")) for n in names):
        cmd += ["-wp-split"]
    (out / "command.json").write_text(json.dumps(cmd, indent=2) + "\n")
    with (out / "wp.log").open("w") as log:
        run = subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT)
    transcript = (out / "wp.log").read_text()
    if run.returncode != 0 or not report.exists():
        raise RuntimeError(transcript[-1600:])
    check_coverage(transcript, names)
    counts = json.loads(report.read_text())
    if conversions:
        names = {n for n in names if n.replace("lp44_", "lp_") in CONVERSIONS}
    if set(counts["wp:functions"]) != names:
        raise RuntimeError(f"WP coverage differs from {sorted(names)}")
    main = counts["wp:global"]["wp:main"]
    if conversions:
        props = [p for section in counts["wp:functions"].values()
                 for p in section if p != "wp:section"]
        pointer = sum("_assert_rte_pointer_value" in p for p in props)
        signed = sum("_assert_rte_signed_downcast" in p for p in props)
        if (main["total"], pointer, signed) != (130, 115, 15):
            raise RuntimeError(f"Changed pointer or conversion coverage {main}")
    qed = counts["wp:global"].get("qed", {}).get("valid", 0)
    pending = re.findall(r"^\[wp\] \[Failed\] Goal typed_(\w+)(?: \(Stronger\))?$", transcript, re.M)
    exports = list(dest.rglob("*.why"))
    files = {p.name.split("_Why3_Z3_")[0]: p for p in exports}
    if (len(exports) != len(files) or set(files) != set(pending) or len(files) != len(pending)
            or main["total"] == 0 or main.get("valid", 0) != qed
            or main["total"] != qed + len(files)):
        raise RuntimeError(f"Incomplete WP export, {main}, {len(files)} task files, "
                           f"difference {set(files) ^ set(pending)}")
    paths = [files[k] for k in sorted(files)]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        valid = list(pool.map(check_task, [(p, timeout) for p in paths]))
    failed = [k for k, ok in zip(sorted(files), valid) if not ok]
    z3, cvc4 = valid.count("z3"), valid.count("cvc4")
    print(f"ML-DSA-{mode}  {len(names)} functions  Qed {qed}  Z3 {z3}  CVC4 {cvc4}  "
          f"total {qed + z3 + cvc4}/{main['total']}", flush=True)
    for goal in failed:
        print(f"  UNPROVED {goal}")
    result = {"mode": mode, "functions": sorted(names), "total": main["total"],
              "Qed": qed, "Z3": z3, "CVC4": cvc4, "unproved": failed}
    (out / "checked.json").write_text(json.dumps(result, indent=2) + "\n")
    return not failed


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    suites = dict(GROUPS)
    suites["conversions"] = [name for group in GROUPS.values() for name in group]
    ap.add_argument("--group", choices=sorted(suites), action="append")
    ap.add_argument("--mode", type=int, choices=(44, 65), action="append")
    ap.add_argument("--out", type=Path, help="keep reports in a new directory")
    ap.add_argument("--timeout", type=int, default=20)
    ap.add_argument("--jobs", type=int, default=2)
    args = ap.parse_args()
    if args.jobs < 1 or args.timeout < 1:
        ap.error("jobs and timeout must be positive")
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        if args.out:
            root = args.out.resolve()
            root.mkdir()
        results = []
        for group in args.group or suites:
            for mode in args.mode or [44, 65]:
                print(group, end="  ", flush=True)
                results.append(verify(root / f"{group}-{mode}", mode, suites[group],
                                      args.timeout, args.jobs, group == "conversions"))
        return int(not all(results))


if __name__ == "__main__":
    raise SystemExit(main())
