"""Independent exact checks for the conditional work and probability bounds."""

from fractions import Fraction as F
from itertools import product
from unittest import TestCase, main

from quantum_forgery import toy_scores
from resource_bounds import Q, price


BUDGET = 2**128
CEILING = BUDGET + 2**122 + 2**113


def overhead(r, t):
    """Sum the four probability charges before any rounding."""
    digests = 2*r + t + 1
    return (F(1, 2**918) + F(4*(2*r)**2, 2**256) + F(4*(2*r)**2, 2**512)
            + F(4096*(digests+1)**3, 2**512))


class Conditional128(TestCase):
    def test_rounding_with_supplied_low_bits(self):
        # Check both edges of every rounding cell and the half-step ties.
        for hi in range(1024):
            first = max(0, 8192*hi-4095)
            last = min(Q-1, 8192*hi+4096)
            for x in (first, 8192*hi, last):
                self.assertEqual((x+4095)//8192, hi)
                lo = x-8192*hi
                self.assertIn(lo, range(-4095, 4097))
                self.assertEqual(8192*hi+lo, x)
        self.assertEqual((4096+4095)//8192, 0)
        self.assertEqual((4097+4095)//8192, 1)

    def test_structured_game(self):
        # Retain the very same column on every branch. A synthetic lift
        # from the middle cell gives a different score in this example.
        rows = [toy_scores(i) for i in range(6)]
        weights = (1, 2, 0, 0, 0, 1)
        s, f, charged, pair = (sum(w*row[i] for w, row in zip(weights, rows))/4
                               for i in range(4))
        self.assertEqual(s, f+charged)
        self.assertGreater(charged, 0)
        self.assertLess(charged, pair)
        public_only = (rows[0][1] + 2*sum(row[1] for row in rows[1:4])/3
                       + (rows[4][1]+rows[5][1])/2)/4
        self.assertNotEqual(public_only, f)

    def test_exact_loss(self):
        for a, b, e in ((106, 102, 39), (123, 104, 5), (59, 104, 133)):
            r, t = 2**a, 2**b
            units = 1 + 16*r*r*(2**406+2**662) + 4096*(2*r+t+2)**3*2**406
            self.assertEqual(overhead(r, t), F(units, 2**918))
            self.assertLess(overhead(r, t), F(1, 2**e))
            self.assertGreater(overhead(r, t), F(1, 2**(e+1)))

    def test_work_thresholds(self):
        # Both paths have the same sufficient upper bound, counted once.
        for risk in (F(7, 16), F(7, 32) + F(7, 32)):
            for r, t in ((2**106, 2**102), (2**123, 2**104)):
                self.assertLess(risk + overhead(r, t), F(1, 2))
        self.assertLess(31*F(1, 2**133) + overhead(2**59, 2**104), F(1, 2**128))
        self.assertGreater(F(1, 2**128) + overhead(0, 0), F(1, 2**128))

    def test_reservations(self):
        # The price is affine. Check all three extreme allocations, and
        # an interior split with the entire remaining budget spent locally.
        for r, t in ((0, 0), (2**106, 0), (0, 2**102), (2**104, 2**101)):
            w = BUDGET - r*2**22 - t*2**26
            self.assertGreaterEqual(w, 0)
            for job in ("decision", "target"):
                bill, history, _ = price("trie", job, w, r, t)
                self.assertLessEqual(bill, CEILING)
                self.assertLess(history, 2**127)
        self.assertLess(F(CEILING-BUDGET, BUDGET), F(157, 10000))
        self.assertGreater(2**22*(2**106+1), BUDGET)
        self.assertGreater(2**26*(2**102+1), BUDGET)

    def test_cost_sensitivity(self):
        for job, w in product(("decision", "target"), (0, BUDGET)):
            bill = price("trie", job, w, 2**123, 2**104)[0]
            self.assertGreater(bill, CEILING)
            self.assertLess(bill, 2**146)
        # A coherent read cannot be silently replaced by a linear scan,
        # or made much more expensive without recomputing the ceiling.
        for layout, memory in (("scan", 1), ("trie", 1024)):
            bill = price(layout, "target", 0, 2**105, 2**101, memory)[0]
            self.assertGreater(bill, CEILING)


if __name__ == "__main__":
    main()
