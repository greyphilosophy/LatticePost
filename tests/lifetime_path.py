"""Compare both C constructors and the Lean ownership model on public fixtures."""
from itertools import product
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from key_path import cases

HERE = Path(__file__).resolve().parent


def schedules():
    # Writability, caller size, budget, allocation mask, replies and reported
    # lengths of each export, then a failure during expansion.
    for w, d, b, mask in product((0, 1), (-1, 0, 1), (0, 17), range(8)):
        yield w, d, b, mask, 1, 0, 1, 0, 0
    for p, u, s, v in product((-1, 0, 1, 2), (-1, 0, 1), (-1, 0, 1, 2), (-1, 0, 1)):
        yield 1, 0, 1, 7, p, u, s, v, 0
    for fault in range(6):
        yield 1, 0, 2**64-1, 7, 1, 0, 1, 0, fault


class LifetimePath(unittest.TestCase):
    def compare(self, mode, raw_len):
        flags = ["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wconversion",
                 "-Wsign-conversion", "-UNDEBUG"]
        if os.environ.get("LP_SANITIZE") == "1":
            flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                      "-fno-omit-frame-pointer", "-no-pie"]
        name, (buffers, _, expected) = next(cases(mode))
        self.assertEqual((name, expected[0]), ("valid", 1))
        rows = list(schedules())
        controls = "".join(" ".join(map(str, row))+"\n" for row in rows).encode("ascii")
        lean = subprocess.check_output(["lean", "-DwarningAsError=true", "--run",
                                        HERE/"LifeCases.lean", str(mode)], input=controls)
        with TemporaryDirectory() as tmp:
            binary = Path(tmp)/"constructor"
            subprocess.run([os.environ.get("CC", "cc"), *flags, f"-DLP_ML_DSA={mode}",
                            HERE/"lifetime_path.c", "-lcrypto", "-o", binary], check=True)
            compiled = subprocess.check_output([binary], input=buffers[raw_len:]+buffers[:raw_len]+controls)
        self.assertEqual(len(compiled.splitlines()), len(rows))
        self.assertEqual(len(lean.splitlines()), len(rows))
        for row, c, model in zip(rows, compiled.splitlines(), lean.splitlines()):
            with self.subTest(mode=mode, schedule=row):
                self.assertEqual(c, model)
                w, d, b, mask, p, u, s, v, fault = row
                valid = w and not d and b
                ok = valid and mask == 7 and (p, u, s, v, fault) == (1, 0, 1, 0, 0)
                self.assertEqual(c.split()[:2], [b"1", str(b).encode()] if ok else [b"0", b"0"])

    def test_44(self):
        self.compare(44, 2560)

    def test_65(self):
        self.compare(65, 4032)


if __name__ == "__main__":
    unittest.main()
