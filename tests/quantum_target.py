"""Independent arithmetic and small games for the quantum target comparison."""

from fractions import Fraction as F
from itertools import product
from unittest import TestCase, main

from fixed_checks import Q, GAMMA, decompose
from quantum_forgery import toy_scores
from reference import centered


class QuantumTarget(TestCase):
    def test_full_residue_range(self):
        # Use the reference decomposition, including the exceptional cell.
        alpha = 2*GAMMA
        ordinary = marked = 0
        for x in range(Q):
            hi, lo = decompose(x)
            changed = (hi + (1 if lo > 0 else -1)) % 16
            ordinary = max(ordinary, abs(centered(alpha*hi-x)))
            marked = max(marked, abs(centered(alpha*changed-x)))
        self.assertEqual((ordinary, marked), (261888, 523777))
        self.assertEqual((ordinary+49*4096, marked+49*4096), (462592, 724481))

    def test_small_rounding_support(self):
        # Unequal end cells plus witnesses with the same rounded image.
        cells = (0, 0, 1, 1, 1, 1, 2, 2, 2)
        keys = [(0, 0), (0, 1), (2, 3), (8, 0)]
        public = lambda t: tuple(cells[x] for x in t)
        image = {public(t) for t in keys}
        hits = [t for t in product(range(9), repeat=2) if public(t) in image]
        self.assertEqual(len(hits), 4 + 16 + 6)
        self.assertLessEqual(len(hits), len(keys) * 4**2)
        self.assertTrue(all(t in hits for t in keys))
        self.assertLess(9**2816 * 8192**1536 * 2**6431, Q**1536)
        self.assertGreaterEqual(9**2816 * 8192**1536 * 2**6432, Q**1536)

    def test_one_decision_test(self):
        # Retry, private overrides and measured branches in the four-address model.
        scores = [toy_scores(col) for col in range(6)]
        uniform = sum(row[0] for row in scores)/6
        target = sum(scores[-col % 6][1] for col in range(6))/6
        charged = sum(row[2] for row in scores)/6
        pairs = sum(row[3] for row in scores)/6
        self.assertEqual(uniform, target+charged)
        self.assertTrue(0 < charged < pairs)
        # Two backgrounds with gaps of opposite signs. Mix before taking abs.
        a, b = min(row[0] for row in scores), max(row[0] for row in scores)
        self.assertLess(a, uniform)
        self.assertGreater(b, uniform)
        structured = (a+b)/2
        gap = abs(structured-uniform)
        self.assertLess(gap, (abs(a-uniform)+abs(b-uniform))/2)
        self.assertLessEqual(structured, target+gap+pairs)

    def test_query_caps(self):
        for r, loss_bits, digest_bits in [(2**59, 133, 185), (2**123, 5, 125)]:
            self.assertLessEqual(3*r+1, 2**125)
            loss = 4*(2*r)**2 * (F(2)**-256+F(2)**-512) + F(2)**-918
            self.assertLess(loss, F(2)**-loss_bits)
            self.assertGreater(loss, F(2)**-(loss_bits+1))
            reads = 2*r + 2**104 + 1
            self.assertLess(4096*(reads+1)**3, 2**(512-digest_bits))
        self.assertEqual(sum(F(2)**-n for n in (129, 130, 131, 133)), F(29, 32)*F(2)**-128)
        self.assertEqual(2*F(7, 32) + 2*F(1, 32), F(1, 2))


if __name__ == "__main__":
    main()
