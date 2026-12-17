"""Exact checks for docs/wide-profiles.md. No key generation or grinding."""

from fractions import Fraction
from math import comb
import unittest


RADICES = (*range(2, 65, 2), 512)
N, BETA, MAX_Z, MODULUS = 1280, 196, 524091, 8380417
Q, JOB, T = 2**64, 2**40, 2**104
SIM = Fraction(T * (2*Q + T), 2**2301)


def width(k):
    return MAX_Z // (k // 2)


def capacity(k):
    return ((k**N).bit_length() - 1) // 8


def gate(k):
    return Fraction(width(k), width(k) + 2*BETA)**N


def tag(k):
    return {2: 1, 4: 2, 512: 255}.get(k, k)


def decode(digits, k):
    if len(digits) != N or any(not 0 <= d < k for d in digits):
        return None
    x = 0
    for digit in reversed(digits):
        x = x*k + digit
    return x if x < 256**capacity(k) else None


class WideProfiles(unittest.TestCase):
    def test_framing(self):
        self.assertEqual(len(RADICES), 33)
        self.assertEqual(len(set(map(tag, RADICES))), len(RADICES))
        prefix = 64 + 2 + len(b"Test only / ML-DSA-65 recovery / v1\0") + 1
        self.assertEqual(prefix, 103)
        for k in RADICES:
            self.assertTrue(0 < tag(k) < 256)
            self.assertNotIn(prefix + capacity(k), {34, 48, 66, 832, 1952})
        # An unframed variable-length extension would break length separation.
        self.assertEqual(prefix + 729, 832)

    def test_codec_boundaries(self):
        for k in RADICES:
            limit = 256**capacity(k)
            self.assertLessEqual(limit, k**N)
            self.assertLess(k**N, 256*limit)
            for value in (0, 1, limit-1, limit, k**N-1):
                digits, x = [], value
                for _ in range(N):
                    x, d = divmod(x, k)
                    digits.append(d)
                if x:
                    self.assertEqual(value, k**N)
                    self.assertEqual(limit, value)
                    continue
                self.assertEqual(decode(digits, k), value if value < limit else None)
            self.assertIsNone(decode([0]*(N-1), k))
            self.assertIsNone(decode([k] + [0]*(N-1), k))

    def test_intervals_and_full_margin(self):
        for k in RADICES:
            half, w = k//2, width(k)
            self.assertLessEqual(half*w, MAX_Z)
            self.assertGreater(half*(w+1), MAX_Z)
            self.assertTrue(2439 <= w + 2*BETA <= 524483)
            for j in range(k):
                lo = (j-half)*w + (j >= half)
                hi = lo + w - 1
                self.assertFalse(lo <= 0 <= hi)
                for z in (lo, hi):
                    self.assertLessEqual(abs(z), MAX_Z)
                    self.assertEqual((z - (z > 0))//w + half, j)
                    for shift in (-BETA, BETA):
                        self.assertTrue(lo - BETA <= z - shift <= hi + BETA)
                        self.assertLess(abs(z - shift), 524288)
        self.assertEqual((width(512), width(512) + 392), (2047, 2439))

    def test_parameters_and_gate_bounds(self):
        # Each power b asserts 2^(-b-1) < gate < 2^-b in the independent experiment.
        examples = [(16,640,11), (32,800,21), (34,813,23), (36,827,24),
                    (38,839,26), (40,851,27), (42,862,28), (44,873,30),
                    (64,960,43), (512,1440,323)]
        for k, size, b in examples:
            self.assertEqual(capacity(k), size)
            self.assertTrue(Fraction(1, 2**(b+1)) < gate(k) < Fraction(1, 2**b))
        self.assertLess(JOB*gate(64) + SIM, Fraction(78, 1000))
        self.assertLess(JOB*gate(512) + SIM, Fraction(1, 2**283))
        self.assertLess(2**34*gate(64) + SIM, Fraction(122, 100000))
        self.assertLess(2**34*gate(512) + SIM, Fraction(1, 2**289))

    def test_joint_peak(self):
        minimum = min(width(k) + 2*BETA for k in RADICES)
        p = Fraction(4*261888 + 1, MODULUS)
        e2 = len(RADICES)*(p**6 + Fraction(1, minimum**5))**256
        self.assertTrue(Fraction(1, 2**4604) < e2 < Fraction(1, 2**4602))

    def test_buffers(self):
        # Monotonicity of a binomial upper tail justifies testing the worst
        # remainder. Rejection probability is remainder / 2^32, not 1/S.
        b = 2**32
        a = max(b % (width(k) + 2*BETA) for k in RADICES)
        self.assertEqual(a, 500492)
        bad = sum(comb(1325, i)*a**i*(b-a)**(1325-i) for i in range(46, 1326))
        self.assertLess(bad*2**317, b**1325)

    def test_single_key_budget(self):
        self.assertEqual(T, JOB*2**64)
        self.assertLess(SIM, Fraction(1, 2**2092))
        self.assertLess(Fraction(9**2816, MODULUS**1536), Fraction(1, 2**26399))
        buffers = (Fraction(T, 2**317) + Fraction(30, 2**586) + Fraction(11, 2**285)
                   + SIM + Fraction(T, 2**325))
        self.assertLess(buffers, Fraction(1, 2**212))
        seeded = Q*(Fraction(1, 2**256) + Fraction(1, 2**512))
        self.assertLess(seeded + buffers, Fraction(1, 2**191))
        # Separate ideal assumptions. All digest evaluations are charged,
        # even when recomputed on every attempt, not merely once per job.
        r = 2**105
        digest = Fraction(r*(r-1), 2**513)
        self.assertLess(digest, Fraction(1, 2**303))
        f = T + 2**64 + 1
        bridge = Fraction(Q*f + Q*(Q-1)//2, 2**384)
        self.assertLess(bridge, Fraction(1, 2**215))
        # A sufficient allocation only. No hardness premise is proved here.
        ideal_terms = SIM + digest + bridge
        self.assertLess(ideal_terms + 2*Fraction(1, 2**131), Fraction(1, 2**128))


if __name__ == "__main__":
    unittest.main(verbosity=2)
