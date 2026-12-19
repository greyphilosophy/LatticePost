"""Reconcile all WP groups, Clang sites and termination checks for both builds."""
import argparse
import json
from pathlib import Path
import re
import tempfile

import memory_bridge
from annotate import HERE, prepare
from flow import TARGET, canonical, extract, generate, require
from wp import CONVERSIONS, GROUPS, check_coverage

TABLE = HERE / "coverage.md"


def read(path):
    return json.loads(path.read_text())


def review(root, mode, sources):
    counts = {}
    suites = dict(GROUPS, conversions=CONVERSIONS)
    for group, names in suites.items():
        folder = root / f"{group}-{mode}"
        actual = {name.replace("lp_", "lp44_") if mode == 44 else name for name in names}
        expected = {p.relative_to(sources) for p in sources.rglob("*") if p.is_file()}
        bindings = {p.relative_to(folder) for p in (folder / "include").rglob("*") if p.is_file()}
        require(bindings == {p for p in expected if p.parts[0] == "include"}, "Header coverage")
        for file in expected:
            require((folder / file).read_bytes() == (sources / file).read_bytes(),
                    f"Stale source or contracts at {folder / file}")
        cmd = read(folder / "command.json")
        require("-wp-rte" in cmd and "-wp" in cmd and "offline" in cmd
                and any(f"-DLP_ML_DSA={mode}" in arg for arg in cmd), "Wrong WP command")
        if group == "conversions":
            require("-warn-invalid-pointer" in cmd and "-warn-signed-downcast" in cmd,
                    "Missing conversion flags")
        require(cmd[cmd.index("-wp-model") + 1] == "Typed", "Wrong WP memory model")
        result = read(folder / "checked.json")
        raw = read(folder / "report.json")
        transcript = (folder / "wp.log").read_text()
        annotated = actual
        if group == "conversions":
            annotated = {name.replace("lp_", "lp44_") if mode == 44 else name
                         for batch in GROUPS.values() for name in batch}
        check_coverage(transcript, annotated)
        require(result["mode"] == mode and set(result["functions"]) == actual
                and set(raw["wp:functions"]) == actual, "Wrong functions or mode")
        main = raw["wp:global"]["wp:main"]
        require(not result["unproved"] and result["total"] == main["total"]
                and result["Qed"] == main.get("valid", 0)
                and result["Qed"]+result["Z3"]+result["CVC4"] == result["total"],
                f"Incomplete checks in {folder}")
        tasks = list((folder / "tasks").rglob("*.why"))
        require(len(tasks) == result["Z3"] + result["CVC4"], "Missing external tasks")
        for path in tasks:
            require(path.parent == folder / "tasks" / "typed", "Wrong WP task directory")
            require(path.with_suffix(".log").read_bytes().splitlines().count(b"unsat") == 1,
                    f"Missing external proof for {path}")
        if group == "conversions":
            props = [p for section in raw["wp:functions"].values()
                     for p in section if p != "wp:section"]
            require(sum("_assert_rte_pointer_value" in p for p in props) == 115
                    and sum("_assert_rte_signed_downcast" in p for p in props) == 15,
                    "Changed extra runtime checks")
            require(main["total"] == 130, "Conversion group accounting")
        for symbol, props in raw["wp:functions"].items():
            name = canonical(symbol)
            variants = [value["wp:main"]["total"] for prop, value in props.items()
                        if re.fullmatch(r"\w+_loop_variant(?:_\d+)?", prop)]
            goals = props["wp:section"]["wp:main"]["total"]
            if group == "conversions":
                counts[name] = (counts[name][0] + goals, counts[name][1])
                continue
            require(name not in counts and goals > 0 and all(n >= 2 for n in variants),
                    "Missing or duplicated obligations for " + name)
            counts[name] = (goals, len(variants))
        require(sum(p["wp:section"]["wp:main"]["total"] for p in raw["wp:functions"].values())
                == result["total"], "Group accounting")
    return counts


def render(rows):
    text = [
        "# Verification coverage", "",
        "The counts below come from the pinned C and the proof reports. Each mode",
        "has a separate WP run. Both produce the same abstract source dependencies.",
        "The last two columns count discharged WP obligations, including split paths,",
        "frame checks, call preconditions, loop variants and postconditions. Each",
        "mode includes 115 pointer formation and 15 signed conversion checks. These",
        "counts measure coverage only. See the [contract scope](README.md) and",
        "[observable events](flow.md) before interpreting the results.", "",
        "| C function | Loops | Subscripts | Flow rules | WP 44 | WP 65 |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for name, values in rows.items():
        text.append("| " + chr(96) + name + chr(96) + " | " + " | ".join(map(str, values)) + " |")
    totals = [sum(values[i] for values in rows.values()) for i in range(5)]
    text.extend(["| **Total** | " + " | ".join(map(str, totals)) + " |", "",
                 "Mode 44 uses the lp44 prefix on public symbols. This table uses their",
                 "common source names. Each loop's report includes the variant decrease",
                 "and nonnegativity checks. Subscripts count sites in the Clang AST.",
                 "Other modeled address calculations include member access, address",
                 "formation and pointer offsets. See the extraction rules for details.", ""])
    return "\n".join(text)


def summarize(root, clang):
    rows = {}
    with tempfile.TemporaryDirectory() as tmp:
        sources = Path(tmp)
        prepare(sources)
        for mode in (44, 65):
            require(generate(clang, mode) == TARGET.read_text(), "Stale trace certificates")
            modules, _ = extract(clang, mode)
            counts = review(root, mode, sources)
            require(set(counts) == {m.name for m in modules}, "Incomplete call graph")
            for m in modules:
                goals, variants = counts[m.name]
                stats = [m.stats["loop"], m.stats["index"], len(m.rules)]
                require(stats[0] == variants, f"Loop accounting for {m.name}")
                row = rows.setdefault(m.name, stats.copy())
                require(row[:3] == stats, "Mode mismatch")
                row.append(goals)
    memory_bridge.check(root)
    return render(rows)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("reports", type=Path, help="complete wp.py --out directory")
    ap.add_argument("--clang", default="clang")
    ap.add_argument("--write", action="store_true", help="refresh the tracked coverage table")
    args = ap.parse_args()
    text = summarize(args.reports, args.clang)
    if args.write:
        TABLE.write_text(text)
    else:
        require(text == TABLE.read_text(), "Review changed coverage counts")
    print(next(line for line in text.splitlines() if line.startswith("| **Total**")))


if __name__ == "__main__":
    main()
