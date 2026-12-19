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


def instrument():
    text = (HERE.parent / "reference" / "checks.h").read_text()
    for i, expr in enumerate(("x", "(x >> 8)", "(x >> 16)")):
        site = f"out[{i}] |= (uint8_t){expr};"
        if text.count(site) != 1:
            raise ValueError(f"Review OR assignment {i}")
        text = text.replace(site, f"observed_or(out+{i}, (uint8_t){expr});")
    return text


class WriterPath(unittest.TestCase):
    def check_mode(self, mode, signature, seed, size, bits, high):
        with TemporaryDirectory() as tmp:
            binary = Path(tmp) / "writer"
            root = Path(tmp)
            command = [os.environ.get("CC", "cc"), "-std=c11", "-Wall", "-Wextra",
                       "-Werror", "-O2", "-Wconversion", "-Wsign-conversion",
                       f"-DLP_ML_DSA={mode}", HERE/"writer_path.c", "-o", binary]
            if os.environ.get("LP_SANITIZE") == "1":
                command[1:1] = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                                "-fno-omit-frame-pointer", "-no-pie"]
            subprocess.run(command, check=True)
            c = subprocess.check_output([binary])
            (root/"observed.h").write_text(instrument())
            subprocess.run(command[:1] + ["-DRECORD_WRITES", "-I", root, "-I",
                                         HERE.parent/"reference"] + command[1:], check=True)
            self.assertEqual(subprocess.check_output([binary], cwd=root), c)
            lean = subprocess.check_output(["lean", "-s", "65536", "-DwarningAsError=true",
                                            "--run", HERE/"WriterCases.lean", str(mode),
                                            root/"lean-writer.bin"])
            observed = (root/"writer.bin").read_bytes()
            events = (root/"lean-writer.bin").read_bytes()
            # Each OR assignment gives one 4-byte load and one 4-byte store record.
            # Two of every four six-bit fields cross a byte boundary. Four-bit fields
            # each fit in a single byte. Both commitment layouts need 1536 pairs.
            pairs = 3 * (size * 8 // bits) + 1536
            self.assertEqual(len(observed), 4 * pairs * 8)
            self.assertEqual(len(events), len(observed))
            if events != observed:
                first = next(j for j, (x, y) in enumerate(zip(events, observed)) if x != y)
                self.fail(f"Mode {mode} packing event {first // 4} differs")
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
