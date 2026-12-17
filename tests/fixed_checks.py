"""Differential tests on synthetic coefficients only. Needs a C11 compiler."""

import ctypes as c
import os
from pathlib import Path
import random
import subprocess
import tempfile
import unittest
from typing import NamedTuple

Q, GAMMA, BETA = 8380417, 261888, 196
RADICES = (*range(2, 65, 2), 512)
Visits = c.c_uint32 * 3


class Layout(NamedTuple):
    level: int
    k: int
    l: int
    gamma: int
    beta: int
    tau: int
    omega: int
    bits: int
    seed: int
    suffix: int
    limit: int


DSA65 = Layout(65, 6, 5, GAMMA, BETA, 49, 55, 20, 48, 3261, 524091)
DSA44 = Layout(44, 4, 4, 95232, 78, 39, 80, 18, 32, 2388, 130993)


def decompose(a, gamma=GAMMA):
    # Use centered remainder and the exceptional cell from FIPS 204 Algorithm 36.
    a %= Q
    low = (a + gamma - 1) % (2*gamma) - (gamma - 1)
    if a - low == Q - 1:
        return 0, low - 1
    return (a-low)//(2*gamma), low


def reference(z, lo, width, r, v, layout=DSA65):
    # Independent variable-work oracle. It can stop at the first failure.
    if any(not (l <= x < l+width and abs(x) <= layout.limit) for x, l in zip(z, lo)):
        return None
    hints, counts = [], []
    for i, (a, b) in enumerate(zip(r, v)):
        high, low = decompose(a, layout.gamma)
        if abs(low) >= layout.gamma-layout.beta or abs(b) >= layout.gamma:
            return None
        if decompose(a+b, layout.gamma)[0] != high:
            hints.append(i % 256)
            if len(hints) > layout.omega:
                return None
        if i % 256 == 255:
            counts.append(len(hints))
    packed = sum(((1 << (layout.bits-1))-x) << (layout.bits*i) for i, x in enumerate(z))
    return packed.to_bytes(len(z)*layout.bits//8, 'little') + bytes(hints).ljust(layout.omega, b'\0') + bytes(counts)


class FixedChecks(unittest.TestCase):
    layout = DSA65

    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        so = Path(temp.name)/'checks.so'
        src = Path(__file__).with_suffix('.c')
        extra = ['-fsanitize=undefined', '-fno-sanitize-recover=all'] if os.getenv('LP_UBSAN') == '1' else []
        subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', *extra,
                        f'-DLP_ML_DSA={cls.layout.level}', '-fPIC', '-shared', str(src), '-o', str(so)], check=True)
        cls.finish = c.CDLL(str(so)).finish_trial
        cls.z, cls.w = cls.layout.l*256, cls.layout.k*256
        cls.Vector, cls.Residual = c.c_int32 * cls.z, c.c_int32 * cls.w
        cls.Suffix = c.c_uint8 * cls.layout.suffix
        cls.finish.argtypes = [cls.Vector, cls.Vector, c.c_int32, cls.Residual,
                               cls.Residual, cls.Suffix, Visits]
        cls.finish.restype = c.c_uint32

    def check(self, z, lo, width, r, v, accepted):
        expected = reference(z, lo, width, r, v, self.layout)
        self.assertEqual(expected is not None, accepted)
        out, visits = self.Suffix(*([0xff]*self.layout.suffix)), Visits()
        ok = self.finish(self.Vector(*z), self.Vector(*lo), width, self.Residual(*r),
                         self.Residual(*v), out, visits)
        self.assertEqual(ok, int(accepted))
        self.assertEqual(list(visits), [self.z, self.w, self.w*self.layout.omega])
        self.assertEqual(bytes(out), expected if accepted else bytes(self.layout.suffix))

    def test_profiles_and_rejection_positions(self):
        rng = random.Random(204)
        g = self.layout.gamma
        for k in RADICES:
            half = k//2
            width = self.layout.limit//half
            lo = [j*width + (j >= 0) for j in (rng.randrange(-half, half) for _ in range(self.z))]
            z = [x + rng.choice((0, width-1, rng.randrange(width))) for x in lo]
            r = [(rng.randrange((Q-1)//(2*g))*2*g + rng.randrange(-g//5, g//5)) % Q
                 for _ in range(self.w)]
            v = [rng.randrange(-3*g//4, 3*g//4) for _ in r]
            self.check(z, lo, width, r, v, True)
            for i, shift in ((0, -1), (self.z//2-1, width), (self.z-1, width)):
                altered = z.copy()
                altered[i] = lo[i] + shift
                self.check(altered, lo, width, r, v, False)

    def test_hint_weight_and_wrap(self):
        g, limit = self.layout.gamma, self.layout.omega
        for count in (0, 1, limit-1, limit, limit+1, self.w):
            r, v = [0]*self.w, [0]*self.w
            for i in random.Random(self.layout.level).sample(range(self.w), count):
                # Cross the boundary between the last high digit and zero in both directions.
                r[i], v[i] = ((Q-g+500, -1000) if i % 2 else (Q-g-500, 1000))
            self.check([1]*self.z, [1]*self.z, self.layout.limit, r, v, count <= limit)

    def test_strict_guards(self):
        g, beta, bound = self.layout.gamma, self.layout.beta, self.layout.limit
        for i in (0, 255, 256, self.w-1):
            for sign in (-1, 1):
                for offset in (-1, 0, 1):
                    for guard in ('low', 'v'):
                        r, v = [0]*self.w, [0]*self.w
                        if guard == 'low':
                            r[i] = (sign*(g-beta+offset)) % Q
                        else:
                            v[i] = sign*(g+offset)
                        self.check([-1]*self.z, [-bound]*self.z, bound, r, v, offset < 0)

    def test_signed_representatives(self):
        beta, bound = self.layout.beta, self.layout.limit
        r = [-beta, Q+beta-1, Q-1, 0]*(self.w//4)
        self.check([-bound, bound]*(self.z//2), [-bound, 1]*(self.z//2),
                   bound, r, [0]*self.w, True)


class FixedChecks44(FixedChecks):
    layout = DSA44


if __name__ == '__main__':
    unittest.main(verbosity=2)
