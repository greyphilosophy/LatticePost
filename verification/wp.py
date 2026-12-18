"""Prove source obligations with WP/Qed and offline Why3 SMT-LIB tasks."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import tempfile

from annotate import HERE, prepare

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
    "math": ("mul", "center", "subtract_q", "reduce", "high", "residue"),
    "layout": ("radix", "lp_bytes", "width", "field"),
}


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
        for setting in settings:
            log.write((setting + "\n").encode())
            try:
                result = subprocess.run(["z3", "-smt2", "-in", setting, f"-T:{timeout}"],
                                        input=task, capture_output=True, timeout=timeout + 3)
            except subprocess.TimeoutExpired:
                log.write(b"timeout\n")
                continue
            log.write(result.stdout + result.stderr)
            if result.returncode != 0 or result.stdout.strip() not in {b"timeout", b"unknown"}:
                return result.returncode == 0 and result.stdout.strip() == b"unsat"
    return False


def verify(out, mode, names, timeout, jobs):
    out.mkdir()
    prepare(out)
    names = {s.replace("lp_", "lp44_") if mode == 44 else s for s in names}
    cache = out / "empty"
    cache.mkdir()
    dest = out / "tasks"
    dest.mkdir()
    report = out / "report.json"
    flags = " -DLP_WORD_REDUCE" if "subtract_q" in names else ""
    if "residue" in names or "sample" in names:
        flags += " -DLP_WORD_SAMPLE"
    cmd = ["frama-c", "-c11", "-machdep", "x86_64",
           f"-cpp-extra-args=-I{HERE / 'include'} -DLP_ML_DSA={mode}{flags}",
           "-wp", "-wp-rte", "-wp-model", "Typed", "-wp-cache", "offline",
           "-wp-cache-dir", str(cache), "-wp-out", str(dest), "-wp-prover", "z3",
           "-wp-fct", ",".join(sorted(names)), "-wp-report-json", str(report),
           str(out / "latticepost.c")]
    run = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    (out / "wp.log").write_text(run.stdout)
    if run.returncode != 0 or not report.exists():
        raise RuntimeError(run.stdout[-1600:])
    counts = json.loads(report.read_text())
    if set(counts["wp:functions"]) != names:
        raise RuntimeError(f"WP coverage differs from {sorted(names)}")
    main = counts["wp:global"]["wp:main"]
    qed = counts["wp:global"].get("qed", {}).get("valid", 0)
    pending = re.findall(r"^\[wp\] \[Failed\] Goal typed_(\w+)(?: \(Stronger\))?$", run.stdout, re.M)
    files = {p.name.split("_Why3_Z3_")[0]: p for p in dest.rglob("*.why")}
    if (set(files) != set(pending) or len(files) != len(pending)
            or main["total"] == 0 or main.get("valid", 0) != qed
            or main["total"] != qed + len(files)):
        raise RuntimeError(f"Incomplete WP export, {main}, {len(files)} task files, "
                           f"difference {set(files) ^ set(pending)}")
    paths = [files[k] for k in sorted(files)]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        valid = list(pool.map(check_task, [(p, timeout) for p in paths]))
    failed = [k for k, ok in zip(sorted(files), valid) if not ok]
    print(f"ML-DSA-{mode}  {len(names)} functions  Qed {qed}  Z3 {sum(valid)}  "
          f"total {qed + sum(valid)}/{main['total']}", flush=True)
    for goal in failed:
        print(f"  UNPROVED {goal}")
    return not failed


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--group", choices=sorted(GROUPS), action="append")
    ap.add_argument("--mode", type=int, choices=(44, 65), action="append")
    ap.add_argument("--out", type=Path, help="keep reports in a new directory")
    ap.add_argument("--timeout", type=int, default=5)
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
        for group in args.group or GROUPS:
            for mode in args.mode or [44, 65]:
                print(group, end="  ", flush=True)
                results.append(verify(root / f"{group}-{mode}", mode, GROUPS[group],
                                      args.timeout, args.jobs))
        return int(not all(results))


if __name__ == "__main__":
    raise SystemExit(main())
