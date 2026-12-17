"""Exact checks for docs/security-proof.md. Run with Python 3.11+, no keys required."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, isqrt
import unittest


Q = 8380417
GAMMA = 261888
ALPHA = 2 * GAMMA
BETA = 196


def center(r, q):
    return (r + q // 2) % q - q // 2


def high(r, q, gamma):
    return ((r % q + gamma - 1) // (2 * gamma)) % ((q - 1) // (2 * gamma))


def small_experiment():
    """Compare the full attempt laws in a two-coordinate toy instance.

    Include zero shifts in some coordinates, two rounding rows, nontrivial
    hints and repeated challenge images. Record the programmed point only
    on success. No toy parameter is used by the LatticePost signer.
    """
    q, gamma, beta = 97, 8, 1
    alpha = 2 * gamma
    matrices = [((0, 0), (0, 0)), ((4, 7), (2, 11)), ((31, 2), (2, 13))]
    seeds = (-1, 1, -1)
    boxes = [(-6, -3), (-3, 0), (1, 4), (4, 7)]  # half-open starts and stops
    accepted_hints = set()
    outcomes = set()
    saw_difference = False
    tested = 0
    for mat, s1, s2 in product(matrices, [(1, -1), (0, 1)], [(1, 1), (-1, 0)]):
        def mul(vector):
            return tuple(sum(a * b for a, b in zip(row, vector)) % q for row in mat)

        t = tuple((a + b) % q for a, b in zip(mul(s1), s2))
        t0 = tuple((a + 3) % 8 - 3 for a in t)
        for m, box in enumerate(product(boxes, repeat=2)):
            def hash_seed(w):
                return (m + w[0] + 2 * w[1]) % len(seeds)

            def finish(seed, z, residual, commitment):
                if any(not a <= x < b for x, (a, b) in zip(z, box)):
                    return None
                digits = tuple(high(r, q, gamma) for r in residual)
                low = tuple(center(r - alpha * w, q) for r, w in zip(residual, digits))
                if max(map(abs, low)) >= gamma - beta:
                    return None
                if commitment is not None:
                    assert digits == commitment
                adjusted = tuple((r + seeds[seed] * a) % q for r, a in zip(residual, t0))
                hint = tuple(high(a, q, gamma) != w for a, w in zip(adjusted, digits))
                if sum(hint) > 1:
                    return None
                for value, bit, target in zip(adjusted, hint, digits):
                    digit = high(value, q, gamma)
                    sign = 1 if center(value - alpha * digit, q) > 0 else -1
                    assert (digit + int(bit) * sign) % 6 == target
                accepted_hints.add(sum(hint))
                return seed, z, hint, (m, digits)

            source = list(product(*(range(a - beta, b + beta) for a, b in box)))
            actual, simulated, fixed, feasible = (Counter() for _ in range(4))
            for y in source:
                ay = mul(y)
                w = tuple(high(a, q, gamma) for a in ay)
                for seed, c in enumerate(seeds):
                    z = tuple(a + c * b for a, b in zip(y, s1))
                    residual = tuple((a - c * b) % q for a, b in zip(ay, s2))
                    result = finish(seed, z, residual, w)
                    actual[result] += 1
                    if seed == hash_seed(w):
                        fixed[result] += 1

            # Simulate the gate using its accepted offsets only. All other
            # offsets go straight to the common rejection outcome.
            for z in product(*(range(a, b) for a, b in box)):
                for seed, c in enumerate(seeds):
                    residual = tuple((a - c * b) % q for a, b in zip(mul(z), t))
                    result = finish(seed, z, residual, None)
                    simulated[result] += 1
                    if result and hash_seed(result[-1][1]) == seed:
                        feasible[result] += 1
            simulated[None] += len(source) * len(seeds) - simulated.total()
            feasible[None] = len(source) - feasible.total()
            assert actual == simulated
            assert fixed == feasible
            assert all(v == 1 for k, v in fixed.items() if k is not None)
            saw_difference |= any(fixed[k] * len(seeds) != v for k, v in actual.items())
            outcomes.update(k is None for k in actual)
            tested += 1
    assert accepted_hints == {0, 1} and outcomes == {False, True}
    assert saw_difference
    return tested


class ProofChecks(unittest.TestCase):
    def test_intervals_and_shifts(self):
        for radix, size, width, source in [
            (2, 160, 524091, 524483), (4, 320, 262045, 262437), (6, 413, 174697, 175089)
        ]:
            previous = None
            for j in range(radix):
                k = j - radix // 2
                start = k * width + int(k >= 0)
                end = start + width - 1
                self.assertEqual(end + BETA - (start - BETA) + 1, source)
                if previous is not None:
                    self.assertLess(previous, start)
                previous = end
                for edge in (start, end):
                    self.assertEqual((edge - int(edge > 0)) // width + radix // 2, j)
                    for d in range(-BETA, BETA + 1):
                        self.assertTrue(start - BETA <= edge - d <= end + BETA)
            self.assertTrue(256**size <= radix**1280 < 256**(size+1))

    def test_every_residue(self):
        # The guard interval and the digit cells are contiguous on the circle.
        # Testing both extremes therefore covers every intermediate shift.
        stable, largest_error = 0, 0
        for r in range(Q):
            digit = high(r, Q, GAMMA)
            lo = center(r - ALPHA * digit, Q)
            if abs(lo) < GAMMA - BETA:
                if high(r - BETA, Q, GAMMA) != digit or high(r + BETA, Q, GAMMA) != digit:
                    self.fail(f"unstable high digit at {r}")
                stable += 1
            # Both hint values, including choices an honest signer never emits.
            hinted = (digit + (1 if lo > 0 else -1)) % 16
            largest_error = max(largest_error, abs(lo), abs(center(ALPHA * hinted - r, Q)))
        self.assertEqual(stable, 8374128)
        self.assertLessEqual(largest_error, ALPHA + 1)
        self.assertEqual(ALPHA + 1 + 49 * 4096, 724481)
        self.assertEqual(2 * 724481, 1448962)

    def test_exact_bounds(self):
        self.assertTrue(all(Q % d for d in range(2, isqrt(Q) + 1)))
        self.assertEqual(pow(1753, 256, Q), Q - 1)
        self.assertEqual(Q, 16 * ALPHA + 1)
        p = Fraction(4 * GAMMA + 1, Q)
        e_squared = 3 * (p**6 + Fraction(1, 175089**5))**256
        self.assertLess(e_squared * 2**4606, 1)
        self.assertLess(9**2816 * 2**26399, Q**1536)
        self.assertTrue(2**225 < 2**49 * comb(256, 49) < 2**226)

    def test_classical_probability_budget(self):
        zeta = max(2**19 - BETA, ALPHA + 1 + 4096 * 49)
        strong = max(2 * (2**19 - BETA), 2 * ALPHA + 2)
        self.assertEqual((zeta, strong, 2 * zeta), (724481, 1048184, 1448962))
        d = 2**49 * comb(256, 49)
        peak = Fraction(2**22 + 1, d * 2**22)
        self.assertLess(peak, Fraction(1, 2**225))
        target = Fraction(1, 2**128)
        self.assertLess(2**97 * peak, target)
        self.assertGreater(Fraction(2**98, d), target)
        for queries, bits in [(1, 256), (2**32, 288), (2**64, 320)]:
            self.assertEqual(target**2 / queries, Fraction(1, 2**bits))
            self.assertEqual((target / 2)**2 / queries, Fraction(1, 2**(bits + 2)))

        queries = signing = digests = 2**64
        attempts = 512 * signing
        simulation = Fraction(attempts * (2 * queries + attempts), 2**2303)
        collisions = Fraction(digests * (digests - 1), 2**513)
        self.assertLess(simulation, Fraction(1, 2**2156))
        self.assertLess(queries * peak, Fraction(1, 2**161))
        self.assertLess(collisions, Fraction(1, 2**385))
        self.assertLess(simulation + queries * peak + collisions + target / 8
                        + target / 2, target)

    def test_conditional_work_budget(self):
        # These are thresholds for hypothetical linear success bounds.
        # No attack-cost estimate is an input to the probability theorem.
        work = 2**129
        for log_queries, bits in [(32, 165), (39, 172), (64, 197), (128, 261)]:
            queries = 2**log_queries
            allowed = Fraction(1, 4)**2 / queries
            self.assertEqual(Fraction(work, 2**bits), allowed)
            self.assertGreater(Fraction(work, 2**(bits - 1)), allowed)
            self.assertEqual(Fraction(work, 2**(bits - 2)) * queries, Fraction(1, 2)**2)
        self.assertEqual(Fraction(work, 2**133), Fraction(1, 16))

    def test_direct_and_seeded_budgets(self):
        # The challenge input can be relabeled by its syndrome.
        self.assertEqual(len({ALPHA * w % Q for w in range(16)}), 16)
        for log_cap, log_exp, sim_bits, bridge_bits, target, mlwe, poly in [
                (64, 64, 2156, 255, 2**128, 2**131, 2**129),
                (64, 74, 2156, 245, 2**128, 2**131, 2**129),
                (128, 128, 2028, 127, 2, 16, 4),
                (128, 138, 2028, 117, 2, 16, 4)]:
            cap = 2**log_cap
            t = 512 * cap
            sim = Fraction(t * (2 * cap + t), 2**2303)
            digest = Fraction(cap * (cap - 1), 2**513)
            bridge = Fraction(cap * 2**log_exp + comb(cap, 2), 2**384)
            self.assertLess(sim, Fraction(1, 2**sim_bits))
            self.assertLess(digest, Fraction(1, 2**(513 - 2 * log_cap)))
            self.assertLess(bridge, Fraction(1, 2**bridge_bits))
            direct = sim + Fraction(1, mlwe) + digest + Fraction(1, poly) + bridge
            self.assertLess(direct, Fraction(1, target))
            # Extra costs under the separate assumptions of the appendix.
            seeded = cap * (Fraction(1, 2**256) + Fraction(1, 2**512))
            buffers = (Fraction(t, 2**317) + Fraction(30, 2**586)
                       + Fraction(11, 2**285) + sim + Fraction(t, 2**325))
            self.assertLess(seeded + buffers, Fraction(1, 2**(255 - log_cap)))
            self.assertLess(direct + seeded + buffers, Fraction(1, target))
        self.assertGreater(seeded, Fraction(1, 2**128))
        self.assertEqual(Fraction(2**129, 2**131), Fraction(1, 4))

    def test_polynomial_reduction_parameters(self):
        # The precondition of Jackson, Miller and Wang, Theorem 2.
        radius = ALPHA + 1 + 49 * 4096
        factor = 2 * 256 * (6 + 6)
        limit = Q // 32
        self.assertEqual((factor * radius, limit), (4451211264, 261888))
        self.assertEqual((limit - 1) // factor, 42)
        self.assertLess(42 * factor, limit)
        self.assertGreaterEqual(43 * factor, limit)
        for cap_bits in (64, 128):
            cap = 2**cap_bits
            self.assertLessEqual(cap + 512 * cap + 1, 2**(cap_bits + 10))
        for overhead in (1, 10):
            work = 2**(128 + overhead)
            self.assertEqual(Fraction(work, 2**(132 + overhead)), Fraction(1, 16))
            self.assertEqual(Fraction(work, 2**(130 + overhead)), Fraction(1, 4))

    def test_public_key_lift(self):
        # Count every scalar input to Power2Round independently of the
        # sampler. Both endpoint cells differ from an interior cell.
        cell = Counter((x + 4095) // 8192 for x in range(Q))
        self.assertEqual(set(cell), set(range(1024)))
        self.assertEqual((cell[0], cell[1023]), (4097, 4096))
        coins = 33562624
        for k, size in cell.items():
            first = max(0, 8192*k - 4095)
            last = min(Q-1, 8192*k + 4096)
            self.assertEqual(last - first + 1, size)
            self.assertEqual(coins % size, 0)
            for r in (0, size-1, size, coins-1):
                self.assertEqual((first + r % size + 4095) // 8192, k)
        # A fresh ideal full-width mask must already fall inside the
        # enlarged box. This bounds a single trial, before conditioning.
        for size, bits in [(524483, 1279), (262437, 2557), (175089, 3305)]:
            self.assertLess(size**1280 * 2**bits, (2**20)**1280)
            self.assertGreater(size**1280 * 2**(bits+1), (2**20)**1280)

    def test_lift_preserves_uniform_only(self):
        # Toy modulus 13 and step 4. Enumerate all scalar swaps, including
        # the private coin, and all two-coordinate conditional outputs.
        def bucket(t):
            return (t+1)//4

        def swap(t, r):
            k = bucket(t)
            lo = max(0, 4*k-1)
            size = min(12, 4*k+2) - lo + 1
            return lo + r % size, r - r % size + t - lo

        coins = range(12)
        for t, r in product(range(13), coins):
            y, new = swap(t, r)
            self.assertEqual(bucket(y), bucket(t))
            self.assertIn(new, coins)
            self.assertEqual(swap(y, new), (t, r))

        def lift(t, v):
            return tuple(swap(x, r)[0] for x, r in zip(t, v))

        uniform = list(product(range(13), repeat=2))
        tape = list(product(coins, repeat=2))
        counts = Counter(lift(t, v) for t in uniform for v in tape)
        self.assertEqual(counts, Counter({t: len(tape) for t in uniform}))
        structured = [(x, x) for x in range(13)]
        lifted = Counter(lift(t, v) for t in structured for v in tape)
        self.assertGreater(lifted[0, 1], 0)
        self.assertNotIn((0, 1), structured)
        # One common lift for the whole run preserves repeated observations.
        first = Counter(lift((0, 0), v) for v in tape)
        self.assertEqual(sum(first.values()), len(tape))
        equal_fresh = sum(weight**2 for weight in first.values())
        self.assertEqual(Fraction(equal_fresh, len(tape)**2), Fraction(1, 9))

    def test_paired_comparison(self):
        # All small structured, uniform and public-only counts satisfying
        # the exact noncollision identity. Complement the second branch.
        n = 9
        for first, second, uniform, coll in product(range(n+1), repeat=4):
            if coll > uniform:
                continue
            relifted = uniform - coll
            structured_accept = first + n - second
            uniform_accept = uniform + n - relifted
            self.assertEqual(uniform_accept, n + coll)
            joint = abs(structured_accept - uniform_accept)
            self.assertEqual(joint, abs(first - second - coll))
            self.assertLessEqual(joint, abs(first-uniform) + abs(second-relifted))
            self.assertLessEqual(first, second + joint + coll)
        cap = 2**128
        t = 512 * cap
        sim = Fraction(t * (2*cap+t), 2**2303)
        self.assertLess(sim, Fraction(1, 2**2028))
        self.assertLess(Fraction(1, 4) + 2*Fraction(1, 16) + Fraction(1, 16) + sim,
                        Fraction(1, 2))

    def test_self_target_counts(self):
        d = 2**49 * comb(256, 49)
        width = 2**19 - BETA
        radius = ALPHA + 1 + 49 * 4096
        u = radius + 1
        g = Q**1536
        n = width**1280 * u**1536
        price = u**6 * width**5
        self.assertLess(16**1536 * d * 2**28956, g)
        self.assertGreater(16**1536 * d * 2**28957, g)
        excess = (price + Q**6)**256 - price**256
        self.assertLess(excess * 2**65, price**256)
        self.assertGreater(excess * 2**66, price**256)
        self.assertLess(2 * g * 2**18893, n)
        self.assertGreater(2 * g * 2**18894, n)
        self.assertLess(14**256, Q**43)
        self.assertGreater(14**256, Q**42)
        narrow = 4 * radius + 1
        self.assertLess(2**452 * narrow**1284 * 2**1515, Q**1284)
        for entries, bits in [(64, 161), (128, 97), (223, 2)]:
            self.assertLess(Fraction(2**entries, d) + Fraction(1, 2**1515),
                            Fraction(1, 2**bits))

    def test_all_shifts_in_split_ring(self):
        # X^2 + 1 splits at ±5 modulo 13. Check every matrix and shift
        # in the one-row, one-column version, including deficient ranks.
        q, w = 13, 4
        g, n = q**2, w**4
        points = list(product(range(q), repeat=2))
        collisions = 0
        heavy = missing = 0
        for a, b in points:
            freq = Counter(((a*x - b*y + u) % q, (a*y + b*x + v) % q)
                           for x, y, u, v in product(range(w), repeat=4))
            c = sum(k*k for k in freq.values())
            collisions += c
            good = 2*g*c < 3*n*n
            heavy += not good
            self.assertGreaterEqual(g*c, n*n)
            for s, t in points:
                k = sum(count * freq[(x+s) % q, (y+t) % q]
                        for (x, y), count in freq.items())
                self.assertGreaterEqual(g*(c+k), 2*n*n)
                missing += k == 0
                if good:
                    self.assertGreater(2*g*k, n*n)
        self.assertEqual(heavy, 53)
        self.assertGreater(missing, 0)
        self.assertLessEqual(collisions * (w*w)**2, n*n * (w*w + q)**2)

    def test_shared_response_in_split_ring(self):
        # Allow a zero divisor (4 + X) as one challenge difference.
        q = 17
        points = list(product(range(q), repeat=2))
        replies = [(0, 0), (1, 0), (4, 1)]
        def mul(b, c):
            x, y = b
            z, t = c
            return ((x*z - y*t) % q, (x*t + y*z) % q)
        def near(p, bound):
            return all(min(x, q-x) <= bound for x in p)
        def sub(p, r):
            return tuple((x-y) % q for x, y in zip(p, r))
        exceptional = set()
        ranks = set()
        for c, d in product(replies, repeat=2):
            if c == d:
                continue
            v = sub(c, d)
            rank = sum((v[0] + root*v[1]) % q != 0 for root in (4, -4))
            ranks.add(rank)
            close = {b for b in points if near(mul(b, v), 2)}
            self.assertLessEqual(len(close), 5**rank * q**(2-rank))
            exceptional.update(close)
        self.assertEqual(ranks, {1, 2})
        self.assertTrue(0 < len(exceptional) < len(points))
        # alpha*w - A*z may depend on b. Cover every possible value.
        for b in set(points) - exceptional:
            images = [mul(b, c) for c in replies]
            for rhs in points:
                self.assertLessEqual(sum(near(sub(rhs, y), 1) for y in images), 1)

    def test_complete_toy_distributions(self):
        self.assertTrue(__debug__, "Run with Python assertions enabled")
        self.assertEqual(small_experiment(), 192)

    def test_buffer_tails(self):
        # Upper-tail numerator under a common denominator, including
        # the conservative bound on the challenge sampler's rejection rate.
        def check(n, threshold, a, b, bits):
            numerator = sum(comb(n, i) * a**i * (b - a)**(n - i)
                            for i in range(threshold, n + 1))
            self.assertLess(numerator * 2**bits, b**n)

        for width in (524483, 262437, 175089):
            check(1325, 46, 2**32 % width, 2**32, 317)
        check(341, 86, 2**23 - Q, 2**23, 586)
        check(1000, 745, 7, 16, 285)
        check(248, 200, 48, 256, 325)

    def test_attempt_cap(self):
        for p in (Fraction(0), Fraction(1), Fraction(2, 13)):
            reject = 1 - p
            success = sum(p * reject**i for i in range(512))
            self.assertEqual(success + reject**512, 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
