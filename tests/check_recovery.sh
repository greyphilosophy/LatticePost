#!/bin/sh
# Recheck the stored public observations, separate from the Lean estimates.
set -eu
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

for run in checkpoint recheck; do
    python3 tests/held_summary.py 2 "tests/recovery/$run.csv" > "$tmp/$run.csv"
    cmp "tests/recovery/$run-summary.csv" "$tmp/$run.csv"
    printf 'Verified the %s summary.\n' "$run"
done

python3 tests/completion.py
python3 tests/completion.py --csv > "$tmp/bounds.csv"
cmp docs/completion-bounds.csv "$tmp/bounds.csv"
printf 'Checked all profile rows and Lean certificate inputs.\n'
