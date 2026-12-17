"""Differential tests on synthetic coefficients only. Needs a C11 compiler."""

import ctypes as c
import os
from pathlib import Path
import random
import subprocess
import tempfile
import unittest

Q, GAMMA, BETA = 8380417, 261888, 196
RADICES = (*range(2, 65, 2), 512)
Vector = c.c_int32 * 1280
Residual = c.c_int32 * 1536
Suffix = c.c_uint8 * 3261
Visits = c.c_uint32 * 3


def decompose(a):
    # Use centered remainder and the exceptional cell from FIPS 204 Algorithm 36.
    a %= Q
    low = (a + GAMMA - 1) % (2*GAMMA) - (GAMMA - 1)
    if a - low == Q - 1:
        return 0, low - 1
    return (a-low)//(2*GAMMA), low


def reference(z, lo, width, r, v):
    # Independent variable-work oracle. It can stop at the first failure.
    if any(not (l <= x < l+width and abs(x) <= 524091) for x, l in zip(z, lo)):
        return None
    hints, counts = [], []
    for i, (a, b) in enumerate(zip(r, v)):
        high, low = decompose(a)
        if abs(low) >= GAMMA-BETA or abs(b) >= GAMMA:
            return None
        if decompose(a+b)[0] != high:
            hints.append(i % 256)
            if len(hints) > 55:
                return None
        if i % 256 == 255:
            counts.append(len(hints))
    packed = sum((524288-x) << (20*i) for i, x in enumerate(z))
    return packed.to_bytes(3200, 'little') + bytes(hints).ljust(55, b'\0') + bytes(counts)


class FixedChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        so = Path(temp.name)/'checks.so'
        src = Path(__file__).with_suffix('.c')
        extra = ['-fsanitize=undefined', '-fno-sanitize-recover=all'] if os.getenv('LP_UBSAN') == '1' else []
        subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', *extra,
                        '-fPIC', '-shared', str(src), '-o', str(so)], check=True)
        cls.finish = c.CDLL(str(so)).finish_trial
        cls.finish.argtypes = [Vector, Vector, c.c_int32, Residual, Residual, Suffix, Visits]
        cls.finish.restype = c.c_uint32

    def check(self, z, lo, width, r, v, accepted):
        expected = reference(z, lo, width, r, v)
        self.assertEqual(expected is not None, accepted)
        out, visits = Suffix(*([0xff]*3261)), Visits()
        ok = self.finish(Vector(*z), Vector(*lo), width, Residual(*r), Residual(*v), out, visits)
        self.assertEqual(ok, int(accepted))
        self.assertEqual(list(visits), [1280, 1536, 1536*55])
        self.assertEqual(bytes(out), expected if accepted else bytes(3261))

    def test_profiles_and_rejection_positions(self):
        rng = random.Random(204)
        for k in RADICES:
            half = k//2
            width = 524091//half
            lo = [j*width + (j >= 0) for j in (rng.randrange(-half, half) for _ in range(1280))]
            z = [x + rng.choice((0, width-1, rng.randrange(width))) for x in lo]
            r = [rng.randrange(16)*2*GAMMA + rng.randrange(-50000, 50001) for _ in range(1536)]
            r = [x % Q for x in r]
            v = [rng.randrange(-200704, 200705) for _ in r]
            self.check(z, lo, width, r, v, True)
            for i, shift in ((0, -1), (639, width), (1279, width)):
                altered = z.copy()
                altered[i] = lo[i] + shift
                self.check(altered, lo, width, r, v, False)

    def test_hint_weight_and_wrap(self):
        for count in (0, 1, 54, 55, 56, 1536):
            r, v = [0]*1536, [0]*1536
            for i in random.Random(65).sample(range(1536), count):
                # Cross a high-digit boundary in either direction, including 15 to 0.
                r[i], v[i] = ((Q-200000, -100000) if i % 2 else (15*2*GAMMA+200000, 100000))
            self.check([1]*1280, [1]*1280, 524091, r, v, count <= 55)

    def test_strict_guards(self):
        for i in (0, 255, 256, 1535):
            for sign in (-1, 1):
                for offset in (-1, 0, 1):
                    for guard in ('low', 'v'):
                        r, v = [0]*1536, [0]*1536
                        if guard == 'low':
                            r[i] = (sign*(GAMMA-BETA+offset)) % Q
                        else:
                            v[i] = sign*(GAMMA+offset)
                        self.check([-1]*1280, [-524091]*1280, 524091, r, v, offset < 0)

    def test_signed_representatives(self):
        r = [-196, Q+195, Q-1, 0]*384
        self.check([-524091, 524091]*640, [-524091, 1]*640, 524091, r, [0]*1536, True)


if __name__ == '__main__':
    unittest.main(verbosity=2)
