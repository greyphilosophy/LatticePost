"""Exact synthetic query tests and arithmetic for docs/production.md."""

from fractions import Fraction as F
from itertools import product
from unittest import TestCase, main


def power(k):
    return F(2)**k


def costs(secret_reads, digest_reads):
    attempts, j = 2**104, 2**128
    eps = power(-2301)
    root = power(-1086)
    assert root**2 >= j*eps
    delta = attempts * (root + F(j, 2)*eps + 4*j*j*eps)
    hidden = 4*secret_reads**2 * (power(-256) + power(-512))
    collision = 4096*(digest_reads+1)**3 * power(-512)
    buffers = (attempts*(power(-317) + power(-325)) + delta
               + 30*power(-586) + 11*power(-285))
    return delta, hidden, collision, buffers


def transform(v):
    """Orthogonal mixing on each four-dimensional block."""
    out = []
    for i in range(0, len(v), 4):
        a, b, c, d = v[i:i+4]
        out.extend(((a+b+c+d)/2, (a-b+c-d)/2, (a+b-c-d)/2, (a-b-c+d)/2))
    return out


def run(n, rounds, index):
    """A real unit vector. Each changed call flips the same two-coordinate block."""
    v = [F(1, 8)] * n
    for j in range(rounds):
        if index is not None:
            v[2*index] *= -1
            v[2*index+1] *= -1
        v = transform(v)
        # The same public rotation and phase pattern for every hidden index.
        v = [(-1 if (k+j) % 5 == 0 else 1)*v[(k*5+j+1) % n] for k in range(n)]
    assert sum(x*x for x in v) == 1
    return sum(x*x for x in v[::3])


class QuantumBudget(TestCase):
    def test_nonuniform_unobserved_blocks(self):
        # Include address-dependent rejection weights and both binary outcomes.
        # This models a hidden block, with no measurement of its address.
        for rounds in range(4):
            base = run(64, rounds, None)
            gap = [base - run(64, rounds, i) for i in range(32)]
            weights = [F(i % 7, 32*6) for i in range(32)]
            self.assertLess(sum(weights), 1)
            for sign in (-1, 1):
                self.assertLessEqual(sum(max(0, sign*d) for d in gap), 4*rounds**2)
                self.assertLessEqual(sum(w*sign*d for w, d in zip(weights, gap)),
                                     max(weights)*4*rounds**2)

    def test_one_query_constant(self):
        # Uniform initial state, one phase change and projection back onto
        # that state. The gap approaches the coefficient four.
        for n in (16, 64, 256):
            overlap = F(n-2, n)
            gap = 1-overlap**2
            self.assertEqual(n*gap, 4-F(4, n))
            self.assertGreater(n*gap, 3)

    def test_pair_identity(self):
        for s, ordinary, v, c in product((F(i, 4) for i in range(5)), repeat=4):
            if v+c > 1:
                continue
            yes = (1+s-ordinary)/2
            no = (1+v+c-v)/2
            self.assertLessEqual(s, ordinary + 2*abs(yes-no) + c)
            self.assertEqual(2*(yes-no), s-ordinary-c)

    def test_query_budgets(self):
        self.assertLessEqual(4*(2**125+2**104+1), 2**128)
        delta, hidden, coll, buffers = costs(2**60, 2**105-1)
        self.assertLess(delta, power(-981))
        self.assertLess(buffers, power(-212))
        self.assertLessEqual(coll, power(-185))
        self.assertLess(delta + hidden + coll + buffers, power(-133))
        self.assertLess(delta + hidden + coll + buffers + 3*power(-131), power(-128))
        self.assertLess(sum(costs(2**125, 2**126-1)), F(1, 8))
        seed64 = costs(2**64, 0)[1]
        self.assertTrue(power(-126) < seed64 < power(-125))
        self.assertGreater(costs(2**128, 0)[1], 1)

    def test_mask_volume(self):
        self.assertLess(2**256 * 2**14146, 2439**1280)
        self.assertEqual(5300*2**40, 5_827_411_627_212_800)
        self.assertEqual(5300*9_081_156_850, 48_130_131_305_000)


if __name__ == "__main__":
    main(verbosity=2)
