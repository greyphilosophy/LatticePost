"""Independent checks of the primitive inputs, conditioning and weighted costs."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from unittest import TestCase, main

from conditional128 import BUDGET, CEILING, overhead
from quantum_forgery import probe
from resource_bounds import price, Q, N
from seeded_setup import exchange


def bills(w, r, t):
    ordinary = price("trie", "target", w, r, t)[0] + 2**24
    matrix = (w + 2**26 + 2**24 + r*(2**22 + 3976) +
              t*(2**26 + 2**20) + 2**27 + 1024*t)
    # One ordinary reader and twice the gap of one decision run.
    return ordinary, matrix, 3*ordinary + matrix


class Baseline(TestCase):
    def test_coordinates(self):
        entries = {1280*i + 256*j + k for i, j, k in product(range(6), range(5), range(N))}
        self.assertEqual(entries, set(range(7680)))
        first = {256*j + k for j, k in product(range(5), range(N))}
        second = {1280 + 256*j + k for j, k in product(range(6), range(N))}
        self.assertFalse(first & second)
        self.assertEqual(first | second, set(range(2816)))
        self.assertEqual(set(d-4 for d in range(9)), set(range(-4, 5)))

    def test_polynomial_change_of_coordinates(self):
        # Compare the coefficient and evaluation representations on a
        # deterministic public polynomial fixture, including a wrapped term.
        roots = [pow(1753, 2*int(f"{i:08b}"[::-1], 2)+1, Q) for i in range(N)]
        self.assertEqual(len(set(roots)), N)
        self.assertTrue(all(pow(x, N, Q) == Q-1 for x in roots))
        left = [3*i*i + 7 for i in range(N)]
        right = [i % 9 - 4 for i in range(N)]
        out = [0]*N
        for i, x in enumerate(left):
            for j, y in enumerate(right):
                out[(i+j) % N] += x*y*(1 if i+j < N else -1)

        def at(poly, root):
            v = 0
            for z in reversed(poly):
                v = (v*root + z) % Q
            return v

        for x in roots:
            self.assertEqual(at(left, x)*at(right, x) % Q, at(out, x))

    def test_private_bit_including_aborts(self):
        # The second arm complements every terminal outcome. Neither
        # selecting an arm nor sampling the table depends on the column.
        totals = [F(0)]*4
        for base in product(range(2), repeat=4):
            for j, weight in enumerate(probe(base.__getitem__)):
                for flip, verdict in product((0, 1), (None, False, True)):
                    passed = verdict is not None and bool(verdict) == bool(base[j])
                    bit = int(not passed if flip else passed)
                    totals[2*flip] += weight*bit
                    totals[2*flip+1] += weight*int(passed)
        self.assertEqual(totals[0], totals[1])
        self.assertEqual(totals[2]+totals[3], 3*16)
        self.assertEqual(totals[0]+totals[2], 3*16)

    def test_condition_on_successful_setup(self):
        # Two locations and a one-word output. A rejected prefix uses a
        # completion digit in the total experiment. Check the entire joint
        # output distribution, including the unselected location.
        tapes = tuple(product(range(3), repeat=2))
        all_values, successful = Counter(), Counter()
        for slot, a, b, fallback in product(range(2), tapes, tapes,
                                             product(range(2), repeat=2)):
            outputs = []
            for raw, digit in zip((a, b), fallback):
                swapped, out = exchange(raw, (digit,), 2, 3)
                self.assertEqual([x < 2 for x in swapped], [x < 2 for x in raw])
                outputs.append(out[0])
            key = slot, tuple(outputs)
            all_values[key] += 1
            if any(x < 2 for x in (a, b)[slot]):
                successful[key] += 1
        self.assertEqual(F(sum(successful.values()), sum(all_values.values())), F(8, 9))
        self.assertTrue(all(9*successful[k] == 8*c for k, c in all_values.items()))
        self.assertLess(30*F(1, 2**582) + 11*F(1, 2**280), F(1, 2**276))

    def test_threshold(self):
        err = F(1, 2**39)
        boundary = F(1, 8) - F(1, 2**41)
        self.assertEqual(4*boundary + err, F(1, 2))
        self.assertLess(4*F(1, 9) + err, F(1, 2))
        self.assertGreater(4*F(1, 8) + err, F(1, 2))

    def test_weighted_work(self):
        for reservation, ratio in ((BUDGET, 8*CEILING), (63*2**119, BUDGET)):
            for r, t in ((0, 0), (reservation//2**22, 0), (0, reservation//2**26),
                         (reservation//2**23, reservation//2**27)):
                w = reservation-r*2**22-t*2**26
                o, s, total = bills(w, r, t)
                fixed = 4*(2**26+2**27+2**24)
                self.assertEqual(total, 4*reservation+fixed+r*4*3976+t*(4*2**20+1120))
                self.assertLessEqual(max(o, s), CEILING)
                self.assertLessEqual(131072*total, 65535*ratio)
                self.assertLess(F(total, ratio)+overhead(r, t), F(1, 2))
        self.assertLess(1000*8*CEILING, 8126*BUDGET)
        # The sufficient bound no longer reaches half at the next power.
        self.assertGreater(F(bills(0, 0, 2**99)[2], BUDGET), F(1, 2))


if __name__ == "__main__":
    main()
