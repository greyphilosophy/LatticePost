"""Summarize the optional C retry study and check the published snapshot."""

import csv
from pathlib import Path
from statistics import mean, median
import sys
import unittest


ROOT = Path(__file__).resolve().parents[1]
SIZES = {1: 160, 2: 320, 6: 413, 8: 480, 10: 531, 12: 573, 14: 609, 16: 640}
SIZES44 = {1: 128, 2: 256, 6: 330, 8: 384, 10: 425}
CAP = 131072
SAMPLES = 32


def rows(path, sizes=SIZES):
    records = {tag: {} for tag in sizes}
    with path.open(newline="") as stream:
        reader = csv.reader(stream)
        if next(reader, None) != ["sample", "tag", "bytes", "attempts", "verified"]:
            raise ValueError("Expected the header from tests/retries.c")
        for line, record in enumerate(reader, 2):
            sample, tag, size, attempts, verified = map(int, record)
            if (sizes.get(tag) != size or sample in records[tag] or
                    not 1 <= sample <= SAMPLES or not 1 <= attempts <= CAP or
                    verified not in (0, 1) or (not verified and attempts != CAP)):
                raise ValueError(f"Invalid or duplicate record at line {line}")
            records[tag][sample] = (attempts, verified)

    for tag, data in records.items():
        if len(data) != SAMPLES:
            raise ValueError(f"Incomplete study for tag {tag}")
        tries = [n for n, _ in data.values()]
        early = sum(ok for n, ok in data.values() if n <= 512)
        total = sum(ok for _, ok in data.values())
        yield (f"| {sizes[tag]} | {median(tries):,g} | {mean(tries):,.2f} | "
               f"{max(tries):,} | {early}/{SAMPLES} | {total}/{SAMPLES} |")


class RetryStudy(unittest.TestCase):
    def test_published_counts(self):
        text = (ROOT / "docs" / "research.md").read_text().splitlines()
        for row in rows(Path(__file__).with_suffix(".csv")):
            self.assertIn(row, text)

    def test_published_counts44(self):
        text = (ROOT / "docs" / "ml-dsa-44.md").read_text().splitlines()
        for row in rows(Path(__file__).with_name("retries44.csv"), SIZES44):
            self.assertIn(row, text)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--44":
        print(*rows(Path(sys.argv[2]), SIZES44), sep="\n")
    elif len(sys.argv) == 2 and not sys.argv[1].startswith("-"):
        print(*rows(Path(sys.argv[1])), sep="\n")
    else:
        unittest.main()
