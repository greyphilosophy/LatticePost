"""Exact, small independent checks of the two rounded-key comparisons."""

from fractions import Fraction as F
from itertools import product
from math import prod
from unittest import TestCase, main

from conditional128 import BUDGET, CEILING, overhead
from quantum_forgery import toy_scores
from resource_bounds import price


CELLS = ((0,), (1, 2, 3), (4, 5))
CELL = {i: c for c in CELLS for i in c}
UNIFORM = tuple(range(6))
STRUCTURED = (0, 1, 1, 5)


def mean(values):
    values = list(values)
    return sum(values, F(0))/len(values)


def experiment(values, columns):
    def lift(i):
        return mean(values[j] for j in CELL[i])

    given = mean(values[i] for i in columns)
    ordinary = mean(lift(i) for i in columns)
    # Toss a fair bit. On the second arm, count every non-win.
    paired = mean(values[i] if arm else 1-values[CELL[i][coin % len(CELL[i])]]
                  for i, arm, coin in product(columns, (0, 1), range(6)))
    # Enumerate the three independent private draws at a fixed base table.
    four = mean(values[i] * mean(prod(1-values[j] for j in triple)
                                 for triple in product(CELL[i], repeat=3))
                for i in columns)
    return given, ordinary, paired, four


class RoundedBridge(TestCase):
    def test_unequal_cells_and_both_directions(self):
        positive = negative = False
        # Ordinary success on a measured toy client plus every binary
        # acceptance pattern, including failures and constant readers.
        measured = tuple(toy_scores(i)[1] for i in UNIFORM)
        for values in [measured, *product((F(0), F(1)), repeat=6)]:
            u, v, fair, baseline = experiment(values, UNIFORM)
            f, o, paired, four = experiment(values, STRUCTURED)
            self.assertEqual(u, v)
            self.assertEqual(fair, F(1, 2))
            self.assertEqual(f-o, 2*(paired-fair))
            positive |= f > o
            negative |= f < o
            self.assertLessEqual(baseline, F(27, 256))
            self.assertLessEqual(f, four+3*o)
            self.assertLessEqual(f, abs(four-baseline)+F(27, 256)+3*o)
        self.assertTrue(positive and negative)

    def test_shared_table_before_averaging(self):
        # Equal mixture of two fixed oracles. Conditional restarts cannot
        # split their verdicts. Mixing the tables separately would allow it.
        results = [experiment((F(bit),)*6, STRUCTURED) for bit in (0, 1)]
        self.assertEqual(mean(row[3] for row in results), 0)
        x, y = (mean(row[i] for row in results) for i in (0, 1))
        self.assertEqual(x*(1-y)**3, F(1, 16))

    def test_filter_maximum(self):
        for k in range(257):
            y = F(k, 256)
            gap = 27-256*y*(1-y)**3
            self.assertEqual(gap, (4*y-1)**2*((4*y-5)**2+2))
            self.assertEqual(gap == 0, y == F(1, 4))
        self.assertEqual(experiment((F(1, 4),)*6, UNIFORM)[3], F(27, 256))

    def test_lift_coins(self):
        modulus = 33562624
        for span in (4097, 8192, 4096):
            self.assertEqual(modulus % span, 0)
        self.assertLess(1536*F(2**128 % modulus, 2**128)**2, F(1, 2**195))
        self.assertLess(1536*256 + 30*262144 + 2**22, 2**24)

    def test_small_probability_budget(self):
        # The two terms share 31 units, leaving one for all other losses.
        unit = F(1, 2**133)
        loss = overhead(2**59, 2**104)
        self.assertLess(loss, unit)
        for k in range(16):
            decision = k*unit
            ordinary = (31-2*k)*unit
            self.assertLess(ordinary+2*decision+loss, F(1, 2**128))
        self.assertGreater(32*unit+loss, F(1, 2**128))

    def test_both_reservations(self):
        for r, t in ((0, 0), (2**106, 0), (0, 2**102), (2**104, 2**101)):
            w = BUDGET-2**22*r-2**26*t
            self.assertGreaterEqual(w, 0)
            cost = price("trie", "target", w, r, t)[0]+2**24
            self.assertLessEqual(cost, CEILING)
            self.assertLessEqual(4*cost, 4*CEILING)
        loss = overhead(2**106, 2**102)
        self.assertLess(loss, F(1, 2**39))
        for risk in (F(1, 16)+2*F(3, 16), 3*F(1, 64)+F(9, 32)+F(27, 256)):
            self.assertLess(risk+loss, F(1, 2))


if __name__ == "__main__":
    main()
