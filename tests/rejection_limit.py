"""Exact arithmetic for docs/rejection-limit.md. No keys or signer required."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, factorial, prod
import unittest


N = 1280
BETA = 196
WEIGHT = 49
W = (2 * 524091 + 1) // 512


def sum_counts(n):
    """Counting measure of the sum of n independent uniform [-4,4] draws."""
    counts = Counter({0: 1})
    for _ in range(n):
        nxt = Counter()
        for s, count in counts.items():
            for j in range(-4, 5):
                nxt[s + j] += count
        counts = nxt
    return counts


def moment(width):
    """Right side of the read-49 bound before raising to 1280/49."""
    counts = sum_counts(2 * WEIGHT)
    num = sum(k * max(0, width - abs(j)) ** WEIGHT for j, k in counts.items())
    return Fraction(num, 9 ** (2 * WEIGHT) * width ** WEIGHT)


def gate(width, radius):
    return Fraction(width, width + 2 * radius) ** N


class Limits(unittest.TestCase):
    def test_interior_and_expanded_intervals(self):
        # One independent shift. Count the rejects as well as every output.
        target = range(1, 6)

        def outcomes(masks, shift):
            return Counter(z if z in target else None for z in
                           (y + shift for y in masks))

        for shift in (-1, 0, 1):
            self.assertEqual(outcomes(range(2, 5), shift),
                             Counter(range(2 + shift, 5 + shift)))
            self.assertEqual(outcomes(range(7), shift),
                             Counter(target) + Counter({None: 2}))

    def test_capacity(self):
        self.assertEqual(W, 2047)
        self.assertEqual(512 ** N, 256 ** 1440)
        self.assertTrue(Fraction(1, 2**324) < gate(W, BETA) < Fraction(1, 2**323))
        self.assertLess(512 * gate(W, BETA), Fraction(1, 2**314))

    def test_all_small_targets(self):
        # Every nonnegative 2x2 target with entries up to 3. Each input
        # must at least supply the largest mass asked of it across shifts.
        cells = list(product(range(2), repeat=2))
        for counts in product(range(4), repeat=4):
            p = dict(zip(cells, counts))
            total = sum(max(p[z] for z in cells if all(0 <= a-b <= 2
                            for a, b in zip(y, z))) for y in product(range(4), repeat=2))
            self.assertLessEqual(sum(counts) * 4**2, total * 2**2)
            self.assertEqual(sum(counts) * 4**2 == total * 2**2, len(set(counts)) == 1)

    def test_coverage_deficit(self):
        # Five equally likely translations. Count the minimum deficit
        # of an arbitrary proposal on the union of translated boxes.
        centers = [0, 0, 1, 2, 3]
        m = Counter(z - t for z in range(2) for t in centers)
        k, size = len(centers), 2
        self.assertEqual(sum(m.values()), k * size)
        overlap = Fraction(sum(j*j for j in m.values()), k*k*size)
        for counts in product(range(4), repeat=len(m)):
            scale = sum(counts)
            if not scale:
                continue
            for a in range(scale // size + 1):
                missing = sum(j * max(0, a - x) for j, x in zip(m.values(), counts))
                self.assertLessEqual(Fraction(a*size, scale),
                                     overlap + 2 * Fraction(missing, k*scale))

    def test_structured_shifts(self):
        u = moment(W)
        # Exact integer comparisons after clearing the 49th root.
        self.assertTrue(76000**WEIGHT * u.numerator**N < u.denominator**N)
        self.assertTrue(77000**WEIGHT * u.numerator**N > u.denominator**N)
        self.assertLess(Fraction(512, 76000), Fraction(68, 10000))

    def test_negacyclic_example(self):
        # A small ring with a signed weight-two challenge 1-X. Verify
        # the intersection formula and the read-two inequality by enumeration.
        width = 5
        shifts = [(a+c, b-a, c-b) for a, b, c in product(range(-1, 2), repeat=3)]
        boxes = [{tuple(i-j for i, j in zip(z, s))
                  for z in product(range(width), repeat=3)} for s in shifts]
        intersections = 0
        for (s, left), (t, right) in product(zip(shifts, boxes), repeat=2):
            volume = prod(max(0, width-abs(i-j)) for i, j in zip(s, t))
            self.assertEqual(len(left & right), volume)
            intersections += volume
        overlap = Fraction(intersections, len(boxes)**2 * width**3)
        marginal = sum((width - abs(sum(xs)))**2 for xs in product(range(-1, 2), repeat=4))
        self.assertLessEqual(overlap**2, Fraction(marginal, 3**4 * width**2)**3)

    def test_centered_targets(self):
        # docs/rejection-limit.md, section 4. Exact lower bounds on the
        # expected log likelihood and its exponential, no floating point.
        counts = sum_counts(WEIGHT)
        mean_abs = Fraction(sum(abs(j)*k for j, k in counts.items()), 9**WEIGHT)
        second = Fraction(sum(j*j*k for j, k in counts.items()), 9**WEIGHT)
        self.assertEqual(second, Fraction(980, 3))
        k = 860
        fair = Fraction(sum(comb(N, i) for i in range(k, N+1)), 2**N)
        self.assertGreater(fair, Fraction(1, 2**116))
        eps = Fraction(1, 2**128)
        # The cosine law is at least 7/4 times uniform near the center.
        cosine_floor = 2 - (Fraction(22, 7)*BETA/1024)**2 / 2
        self.assertGreaterEqual(cosine_floor / 2048, Fraction(7, 4*W))
        for factor, ratio, denom, percent in [
            (1, 398, 397, Fraction(73, 100)),
            (Fraction(7, 4), 25000, 24990, Fraction(21, 1000))
        ]:
            slope = Fraction(2, W) * factor
            x_max = slope * BETA
            self.assertLess(x_max, 1)
            log_lower = (2*k-N)*slope*mean_abs - (
                k + (N-k)/(1-x_max)) * slope**2 * second / 2
            self.assertGreater(log_lower, 0)
            self.assertGreater(sum(log_lower**i / factorial(i) for i in range(41)), ratio)
            self.assertLess((1 + eps / fair) / ratio + eps, Fraction(1, denom))
            self.assertLess(1 - Fraction(denom-1, denom)**512, percent)

    def test_sign_event(self):
        # Check the fair tie convention and the centered lower bound on
        # tiny symmetric unimodal laws. Doubled weights avoid rounding.
        for weights in ((1, 1, 1), (3, 2, 1), (5, 0, 0)):
            mass = {x: weights[abs(x)] for x in range(-2, 3)}
            total = sum(mass.values())
            for d in range(-2, 3):
                score = sum(count * (1 + ((z-d)*d < 0) - ((z-d)*d > 0))
                            for z, count in mass.items())
                self.assertGreaterEqual(Fraction(score, total), 1 + Fraction(2*abs(d), 5))

    def test_one_unit_relaxation(self):
        counts = sum_counts(WEIGHT)
        self.assertEqual(counts.total(), 9**49)
        self.assertEqual(sum(k for j, k in counts.items() if abs(j) > 195), 2)
        for width in (524091, 262045):
            ideal = gate(width, 195)
            missing = ideal * Fraction(2*N, width * 9**49)
            self.assertLess(2**33 * missing, Fraction(1, 2**131))
            self.assertGreater(2**73 * missing, Fraction(1, 2**128))
        gain = gate(262045, 195) / gate(262045, 196)
        self.assertTrue(Fraction(10097, 10000) < gain < Fraction(101, 100))
        self.assertLess(gate(W, 195), Fraction(1, 2**322))
        # Two original profiles, with sampling widths reduced by two.
        close = Fraction(4*261888+1, 8380417)**6 + Fraction(1, 262435**5)
        self.assertTrue(2 * 2**4606 * close**256 < 1)


if __name__ == '__main__':
    unittest.main()
