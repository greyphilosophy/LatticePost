"""Exercise compiled lp_sign and the Lean control model on the same public fixture."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

HERE = Path(__file__).resolve().parent


class CallerPath(unittest.TestCase):
    def compare(self, mode, size):
        flags = ["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                 "-Wshadow", "-Wstrict-prototypes", "-UNDEBUG"]
        if os.environ.get("LP_SANITIZE") == "1":
            flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                      "-fno-omit-frame-pointer", "-no-pie"]
        with TemporaryDirectory() as tmp:
            binary, fixture = Path(tmp)/"caller", Path(tmp)/"public"
            subprocess.run([os.environ.get("CC", "cc"), *flags, f"-DLP_ML_DSA={mode}",
                            HERE/"reference.c", "-lcrypto", "-o", binary], check=True)
            output = subprocess.check_output([binary, "receipts"])
            fixture.write_bytes(output[:size])
            rows = [list(map(int, line.split())) for line in output[size:].splitlines()]
            expected = [(count, fault, reply) for count in (0, 1, 3) for fault in range(9)
                        for reply in ((1, 0, -1, 2) if fault == 0 else (1,))]
            self.assertEqual([tuple(row[:3]) for row in rows], expected)
            controls = "".join(f"{n} {fault} {reply}\n" for n, fault, reply in expected)
            lean = subprocess.check_output(["lean", "-s", "65536", "-DwarningAsError=true",
                                            "--run", HERE/"CallerCases.lean", str(mode), fixture],
                                           input=controls, text=True)
            self.assertEqual(len(lean.splitlines()), len(rows))
            for row, line in zip(rows, lean.splitlines()):
                with self.subTest(mode=mode, schedule=row[:3]):
                    self.assertEqual(list(map(int, line.split())), row[3:])

    def test_44(self):
        self.compare(44, 1312+2420)

    def test_65(self):
        self.compare(65, 1952+3309)


if __name__ == "__main__":
    unittest.main()
