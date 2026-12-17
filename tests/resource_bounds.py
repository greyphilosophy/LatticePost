"""Recompute the resource bounds. Run with --report for a priced workload."""

import argparse
import sys
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
from unittest import TestCase, main

Q = 8380417
N = 256
LENGTH = 6*N


def price(layout, job, work, reads, attempts, memory=1, raw=2**22, trial=2**26):
    """Example units and reserved capacities in ResourceBudget.lean."""
    if layout not in ("scan", "trie") or job not in ("decision", "target"):
        raise ValueError("unknown client or layout")
    if min(work, reads, attempts, memory, raw, trial) < 0 or attempts > 2**104:
        raise ValueError("invalid resource count or history capacity")
    key, seed = 832*8, 48*8
    if layout == "scan":
        lookup = 2*attempts*(2*key + 2*(key-1) + 4*seed)
        records = attempts * (key+seed)
        scratch = key-1 + attempts*seed
    else:
        lookup = 2*((832+4)*memory + 3*seed)
        trial += 2**20
        records = 256*128*(1+833*attempts)
        scratch = (832+4)*128
    if job == "decision":
        finish = 2**26 + 1024*attempts
        history = attempts*91*128
    else:
        finish = 2**27 + (32 if layout == "trie" else 256)*attempts
        history = attempts*512
    budget = work + 2**26 + reads*(raw+lookup) + attempts*trial + finish
    return budget, records+history, scratch


def count_at_rank(k, rank, n=N, rows=6, q=Q):
    """Count possible dual vectors for one specified frequency set."""
    m, remainder = divmod(k*rank, n)
    if not m:
        return 0
    gap = n-remainder
    return ((n*(m+1)+gap-1)//gap) * (rows*rank*q)**m


def dual_bound(k):
    return sum(Fraction(comb(N, r)*count_at_rank(k, r), 9**(5*r))
               for r in range(1, N+1))


def target_bound(reads):
    dimension = sum(comb(LENGTH, i)*(Q-1)**i for i in range(reads+1))
    return dimension * Fraction(49, Q)**LENGTH


class ResourceBounds(TestCase):
    def test_prices(self):
        for job, bits, power in [("decision", 130, 309), ("target", 129, 308)]:
            for layout, low, high, rate in [("scan", 179, 243, 245), ("trie", 131, 146, 148)]:
                x, stored, scratch = price(layout, job, 2**128, 2**59, 2**104)
                y = price(layout, job, 2**128, 2**123, 2**104)[0]
                self.assertEqual((x.bit_length(), y.bit_length()), (low, high))
                self.assertLessEqual(x*2**bits, 2**(power-(48 if layout == "trie" else 0)))
                self.assertLess(y*32, 7*2**rate)
                if layout == "trie":
                    self.assertEqual((stored.bit_length(), scratch), (129, 107008))
                else:
                    self.assertEqual(scratch.bit_length(), 113)

    def test_sensitivity(self):
        for layout, slope in [("scan", 0), ("trie", 1672)]:
            x = price(layout, "decision", 0, 13, 21)
            y = price(layout, "decision", 0, 13, 21, 101)
            self.assertEqual(y, (x[0]+100*13*slope, *x[1:]))
        with self.assertRaises(ValueError):
            price("trie", "target", 1, 1, 2**104+1)

    def test_decision(self):
        for k, goal in [(85, Fraction(7, 32)), (10, Fraction(1, 2**130))]:
            self.assertLess(dual_bound(k), goal**2)
            self.assertGreaterEqual(dual_bound(k+1), goal**2)

    def test_target(self):
        for c, r, goal in [(1160, 1103, Fraction(7, 32)), (1155, 1097, Fraction(1, 2**129))]:
            simple = Fraction(4**LENGTH * 2**(23*r), 3**r)*Fraction(49, Q)**LENGTH
            self.assertLessEqual(target_bound(r), simple)
            self.assertLess(simple, goal)
            self.assertLess(Q**c * Fraction(49, Q)**LENGTH, goal)
            self.assertGreaterEqual(Q**(c+1)*Fraction(49, Q)**LENGTH, goal)

    def test_gate_thresholds(self):
        for bits, goal in [(26700, Fraction(7, 32)), (26573, Fraction(1, 2**129))]:
            per_message = Fraction(49, Q)**LENGTH
            self.assertLess(2**(bits-1)*per_message, goal)
            self.assertGreaterEqual(2**bits*per_message, goal)
        # Copying a bit to a fresh wire needs a gate. Relabelling the
        # original input as an output gives one bit of dependence for free.
        for fresh in (True, False):
            live = {3} if fresh else {0}
            initial = len(live & {0, 1, 2})
            gates = [(0, 1), (1, 2), (2, 3)] if fresh else [(1, 2), (0, 1)]
            for i, j in reversed(gates):
                if live & {i, j}:
                    live.update((i, j))
            self.assertEqual(len(live & {0, 1, 2}), initial + len(gates))

    def test_small_trial_cap(self):
        for job in ("decision", "target"):
            for layout, power in [("scan", 84), ("trie", 82)]:
                self.assertEqual(price(layout, job, 0, 2**59, 512)[0].bit_length(), power)

    def test_sampler(self):
        exact = sum(comb(504, k)*48**k*208**(504-k) for k in range(456, 505))
        self.assertLess(exact * 256**48 * 2**476, 256**504)
        self.assertLess(1072**504 * 2**860, 256**504 * 18**456)

    def test_small_column(self):
        # Over F_5[X]/(X^2+1), some triples give a nontrivial kernel.
        # Binning must still distinguish all inputs with the same output.
        seen_collision = False
        for terms in product([(1, 0), (-1, 0), (0, 1), (0, -1)], repeat=3):
            a, b = map(sum, zip(*terms))
            seen = set()
            images = set()
            for x, y in product(range(5), repeat=2):
                out = ((a*x-b*y) % 5, (a*y+b*x) % 5)
                images.add(out)
                seen.add((out, x//2, y//2))
            self.assertEqual(len(seen), 25)
            seen_collision |= len(images) < 25
        self.assertTrue(seen_collision)

    def test_small_spectrum(self):
        # Two rows, one column, n=2, q=5. Enumerate dual inputs and
        # short pairs, with full matrix sums for two examples. The dual map sends
        # (u,v) to ((u-2v)/2,(u+2v)/2) at roots 2 and -2.
        q = 5
        polys = list(product(range(q), repeat=2))
        secrets = [(x + 2*y, x - 2*y) for x, y in product(range(-1, 2), repeat=2)]
        buckets = Counter()
        for y, z in product(polys, repeat=2):
            k = sum(t != 0 for t in y+z)
            if not k:
                continue
            dual = [tuple((3*(x-root*v)) % q for x, v in (y, z)) for root in (2, -2)]
            active = tuple(i for i, pair in enumerate(dual) if any(pair))
            buckets[k, active] += 1
            # Average squared character magnitude over matrices by exact
            # phase counts. Orthogonality cancels each uniform histogram.
            hist = Counter()
            for a, b in product(secrets, repeat=2):
                delta = tuple((a[i]-b[i]) % q for i in range(2))
                coeff = tuple(delta[i]*v % q for i in range(2) for v in dual[i])
                hist[coeff] += 1
            constant = hist[(0,)*4]
            self.assertLessEqual(constant*3**len(active), len(secrets)**2)
            if y == (0, 0) and z in ((1, 0), (1, 2)):
                phases = Counter()
                for coeff, weight in hist.items():
                    for matrix in product(range(q), repeat=4):
                        phases[sum(x*v for x, v in zip(coeff, matrix)) % q] += weight
                self.assertEqual(len({phases[i] for i in range(1, q)}), 1)
                self.assertEqual(phases[0]-phases[1], constant*q**4)
        for k, active in buckets:
            self.assertLessEqual(sum(buckets[i, active] for i in range(1, k+1)),
                                 count_at_rank(k, len(active), 2, 2, q))


def report():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", action="store_true")
    for key, value in dict(work=2**128, reads=2**123, attempts=2**104,
                           memory=1, raw=2**22, trial=2**26).items():
        parser.add_argument("--"+key, type=int, default=value, help=f"integer, default {value}")
    args = vars(parser.parse_args())
    del args["report"]
    if args["reads"] > 2**123 or args["attempts"] > 2**104 or min(args.values()) < 0:
        parser.error("use nonnegative counts, reads <= 2^123, attempts <= 2^104")
    print("Illustrative units only. W, r, T and rates", args)
    print("Layout client    work upper   history bits   lookup scratch bits")
    for layout in ("scan", "trie"):
        for job in ("decision", "target"):
            w, h, s = price(layout, job, **args)
            print(f"{layout:6} {job:9} <2^{w.bit_length():<10} {h}   {s}")


if __name__ == "__main__":
    report() if "--report" in sys.argv else main()
