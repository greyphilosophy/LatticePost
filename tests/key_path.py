"""Compare expand_key and Lean on public, synthetic expanded keys only."""
import hashlib
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from poly_path import INVERT, N, Q, ROOTS, flatten, line, pack, transform

HERE = Path(__file__).resolve().parent


def change(data, pos, mask=1):
    return data[:pos]+bytes([data[pos] ^ mask])+data[pos+1:]


def cases(mode):
    l, k, eta, width = (4, 4, 2, 3) if mode == 44 else (5, 6, 4, 4)
    rho = bytes(range(32))
    blocks, matrix = [], []
    for r in range(k):
        row = []
        for c in range(l):
            block = hashlib.shake_128(rho+bytes([c, r])).digest(1024)
            blocks.append(block)
            words = [int.from_bytes(block[j:j+3], "little") & 0x7fffff
                     for j in range(0, 1023, 3)]
            accepted = [x for x in words if x < Q][:N]
            if len(accepted) != N:
                raise ValueError("incomplete matrix")
            row.append(accepted)
        matrix.append(row)

    # Dense evaluation and interpolation avoid the C/Lean butterfly loop.
    small = [[(i+j) % (2*eta+1)-eta for j in range(N)] for i in range(l+k)]
    first = [transform(s) for s in small[:l]]
    tops, lows = [], []
    for row, second in zip(matrix, small[l:]):
        dot = [sum(a[j]*s[j] for a, s in zip(row, first)) % Q for j in range(N)]
        t = [(v+s) % Q for v, s in zip(transform(dot, INVERT), second)]
        high = [(x+4095)//8192 for x in t]
        tops.extend(high)
        lows.append([x-8192*y for x, y in zip(t, high)])
    pk = rho+pack(tops, 10)
    digest = hashlib.shake_256(pk).digest(64)
    short = [eta-x for x in flatten(small)]
    low = pack([4096-x for x in flatten(lows)], 13)
    header = rho+bytes(range(32, 64))+digest
    raw = header+pack(short, width)+low
    stored = first+[transform(s) for s in small[l:]+lows]
    expected = [1]+ROOTS+list(digest)+flatten(flatten(matrix))+flatten(stored)
    tape = b"".join(blocks)

    def fixture(secret=raw, public=pk, tr=digest, ok=False):
        return secret+public, tr+tape, expected if ok else [0]

    yield "valid", fixture(ok=True)
    yield "opaque bytes", fixture(change(change(raw, 32), 63), ok=True)
    yield "seed", fixture(change(raw, 31))
    yield "digest", fixture(change(raw, 127))
    for label, i, mask in (("first", 0, 1), ("last", -1, 128)):
        digits = short.copy()
        digits[i] = 2*eta+1
        yield label+" short", fixture(header+pack(digits, width)+low)
        j = len(raw)-len(low) if i == 0 else len(raw)-1
        yield label+" low", fixture(change(raw, j, mask))
        # Refresh tr so that header equality cannot reject this changed top.
        pub = change(pk, 32 if i == 0 else len(pk)-1, mask)
        tr = hashlib.shake_256(pub).digest(64)
        yield label+" high", fixture(raw[:64]+tr+raw[128:], pub, tr)


class KeyPath(unittest.TestCase):
    def compare(self, mode):
        flags = ["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wconversion", "-Wsign-conversion"]
        if os.environ.get("LP_SANITIZE") == "1":
            flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                      "-fno-omit-frame-pointer", "-no-pie"]
        samples = list(cases(mode))
        with TemporaryDirectory() as tmp:
            binary = Path(tmp)/"keys"
            subprocess.run([os.environ.get("CC", "cc"), *flags, f"-DLP_ML_DSA={mode}",
                            HERE/"key_path.c", "-lcrypto", "-o", binary], check=True)
            for name, (buffers, _, expected) in samples:
                with self.subTest(mode=mode, case=name, engine="C"):
                    subprocess.run([binary], input=buffers+line(expected), check=True)
        payload = b"".join(line(buffers+tape) for _, (buffers, tape, _) in samples)
        lean = subprocess.check_output(["lean", "-s", "65536", "-DwarningAsError=true",
                                        "--run", HERE/"KeyCases.lean", str(mode)], input=payload)
        outputs = lean.splitlines()
        self.assertEqual(len(outputs), len(samples))
        for (name, (_, _, expected)), result in zip(samples, outputs):
            with self.subTest(mode=mode, case=name, engine="Lean"):
                self.assertEqual(list(map(int, result.split())), expected)

    def test_44(self):
        self.compare(44)

    def test_65(self):
        self.compare(65)


if __name__ == "__main__":
    unittest.main()
