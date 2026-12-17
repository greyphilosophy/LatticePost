"""Small independent checks for strong unforgeability and the relative bounds."""

from fractions import Fraction as F
from itertools import product
from unittest import TestCase, main

from conditional128 import BUDGET, CEILING, overhead
from resource_bounds import price
from wide_profiles import RADICES, capacity, width


class StrongComparison(TestCase):
    def test_exact_packet_replay(self):
        # Toy packets carry a profile, a frame index, a commitment and
        # one of two canonical signatures. Every listed packet verifies.
        packets = tuple(product(range(2), repeat=4))
        kinds = set()
        for transcript in product((None, *packets), repeat=2):
            issued = [sig for sig in transcript if sig is not None]
            for packet in packets:
                strong = packet not in issued
                new_frame = not any(old[:2] == packet[:2] for old in issued)
                prior = [old for old in issued if old[:3] == packet[:3]]
                point = not prior
                repeat = any(old != packet for old in prior)
                self.assertLessEqual(new_frame, point)
                self.assertLessEqual(point, strong)
                self.assertLessEqual(strong, point or repeat)
                if strong:
                    kinds.add((new_frame, point, repeat))
        self.assertEqual(kinds, {(True, True, False), (False, True, False),
                                 (False, False, True)})

    def test_hint_bound_and_uniqueness(self):
        q, step = 8380417, 523776
        # Check both sides of each decision boundary and modular wrap.
        for k, edge, offset in product(range(17), (-step//2, 0, step//2), range(-2, 3)):
            x = (k*step + edge + offset) % q
            hi = ((x+step//2-1)//step) % 16
            low = (x-step*hi+q//2) % q-q//2
            hinted = (hi+(1 if low > 0 else -1)) % 16
            self.assertNotEqual(hinted, hi)
            for digit in (hi, hinted):
                self.assertLessEqual(abs((step*digit-x+q//2) % q-q//2), step+1)

    def test_parameter_alignment(self):
        gamma1, gamma2, beta, tau, d = 2**19, 261888, 196, 49, 13
        self.assertEqual(max(gamma1-beta, 2*gamma2+1+tau*2**(d-1)), 724481)
        reference = max(2*(gamma1-beta), 4*gamma2+2)
        self.assertEqual(reference, 1048184)
        largest = max(width(k)-1 for k in RADICES)
        self.assertEqual(largest, 524090)
        self.assertEqual(reference-max(largest, 2*(2*gamma2+1)), 630)

    def test_uniform_matrix_and_conditional_tables(self):
        # Conditioning preserves the joint law even if the algorithm
        # later reads the same public location and the other location.
        tables = tuple(product(range(3), repeat=2))
        for seed in range(2):
            natural = [(h, h[seed]) for h in tables]
            planted = []
            for h, matrix in product(tables, range(3)):
                rebuilt = h[:seed]+(matrix,)+h[seed+1:]
                planted.append((rebuilt, matrix))
            self.assertEqual(sorted(natural*3), sorted(planted))

    def test_work_and_record_space(self):
        self.assertLessEqual(1+max(map(capacity, RADICES))+3309+768, 8192)
        for r, t in ((0, 0), (2**106, 0), (0, 2**102), (2**104, 2**101)):
            w = BUDGET-r*2**22-t*2**26
            charge = w+2**26+2**24+r*(2**22+3976)+t*(2**26+2**20)+2**27+t*1024
            self.assertLessEqual(charge, CEILING)
            self.assertLessEqual(8192*8*t, 2**118)
        self.assertEqual(price("scan", "target", 0, 0, 1)[0] -
                         price("scan", "target", 0, 0, 0)[0], 2**26+256)

    def test_relative_transfer(self):
        eps = F(1, 2**39)
        self.assertLess(overhead(2**106, 2**102), eps)
        # Hypothetical margins only. These numbers do not estimate hardness.
        loss = 2*F(1, 256)+F(1, 256)+eps
        self.assertGreater(F(1, 2)-loss, F(31, 64))
        self.assertLess(F(1, 8)+2*F(1, 8)+F(1, 16)+eps, F(1, 2))
        self.assertLess(3*F(1, 8)+eps, F(1, 2))


if __name__ == "__main__":
    main()
