"""Compare complete C and Lean writes, including the bytes around each slice."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

HERE = Path(__file__).resolve().parent


def expected(test, length, base, size, bits):
    buf = bytearray(1+(29*k+13) % 255 for k in range(length))
    if test != 3:
        buf[base:base+size] = bytes(size)
    # Independent bit-at-a-time oracle. Keep the existing bits in test 3.
    for k in range(8*size):
        i, t = divmod(k, bits)
        value = (0, 0xffffffff, 0x80000000 | (i*65537+37*i*i+17))[min(test, 2)]
        buf[base+k//8] |= ((value >> t) & 1) << (k % 8)
    return buf


class WriterPath(unittest.TestCase):
    def check_mode(self, mode, signature, seed, size, bits, high):
        with TemporaryDirectory() as tmp:
            binary = Path(tmp) / "writer"
            subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-Wall", "-Wextra",
                            "-Werror", "-O2", "-Wconversion", "-Wsign-conversion",
                            f"-DLP_ML_DSA={mode}", HERE/"writer_path.c", "-o", binary], check=True)
            c = subprocess.check_output([binary])
            lean = subprocess.check_output(["lean", "-s", "65536", "-DwarningAsError=true",
                                            "--run", HERE/"WriterCases.lean", str(mode)])
        self.assertEqual(len(c), 4*(signature+840))
        self.assertEqual(len(c), len(lean))
        pos = 0
        for test in range(4):
            for layout in ((signature, seed, size, bits), (840, 64, 768, high)):
                end = pos+layout[0]
                with self.subTest(mode=mode, bits=layout[3], test=test):
                    self.assertEqual(c[pos:end], lean[pos:end])
                    self.assertEqual(c[pos:end], bytes(expected(test, *layout)))
                pos = end

    def test_44(self):
        self.check_mode(44, 2420, 32, 2304, 18, 6)

    def test_65(self):
        self.check_mode(65, 3309, 48, 3200, 20, 4)


if __name__ == "__main__":
    unittest.main()
