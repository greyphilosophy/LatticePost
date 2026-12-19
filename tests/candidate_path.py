"""Compare the reference encoder and finisher with the executable Lean projection."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from wide_profiles import RADICES, tag

HERE = Path(__file__).resolve().parent


class CandidatePath(unittest.TestCase):
    def check_mode(self, level):
        with TemporaryDirectory() as tmp:
            binary = Path(tmp) / "candidate"
            subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-Wall", "-Wextra",
                            "-Werror", "-O2", f"-DLP_ML_DSA={level}", HERE/"candidate_path.c",
                            "-lcrypto", "-o", binary], check=True)
            c = subprocess.check_output([binary], text=True).splitlines()
            lean = subprocess.check_output(["lean", "-s", "65536", "-DwarningAsError=true",
                                            "--run", HERE/"CandidateCases.lean", str(level)],
                                           text=True).splitlines()
            expected = [(tag(k), case) for k in RADICES for case in ("lower", "0", "1", "2", "3", "4")]
            self.assertEqual(len(expected), 33*6)
            for (t, case), a, b in zip(expected, c, lean, strict=True):
                with self.subTest(mode=level, tag=t, case=case):
                    self.assertTrue(a.startswith(f"{t} {case} "))
                    self.assertEqual(a, b)

    def test_44(self):
        self.check_mode(44)

    def test_65(self):
        self.check_mode(65)


if __name__ == "__main__":
    unittest.main()
