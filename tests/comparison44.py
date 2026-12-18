"""Exact arithmetic and small exhaustive tests for the 44 comparison.
No keys or empirical security estimates are used.
"""
from fractions import Fraction
from itertools import product
from math import comb, lcm
import unittest


Q = 8380417
COINS = 33562624
WORD = 1 << 32


def cell(d):
    return max(0, 8192*d - 4095), 4097 if d == 0 else 4096 if d == 1023 else 8192


def exchange(x, v):
    start, width = cell((x+4095)//8192)
    return start+v % width, v-v % width+(x-start)


def prefix(shake128, raw, table, fallback, n):
    if not shake128 and len(raw) == 832:
        body = int.from_bytes(raw[64:], "little")
        if all((body >> (6*j)) & 63 < 44 for j in range(1024)):
            return (table(raw)+fallback[32:])[:n]
    return fallback[:n]


class Comparison44(unittest.TestCase):
    def test_exact_lift(self):
        self.assertEqual(lcm(4096, 4097, 8192), COINS)
        end = 0
        for d in range(1024):
            start, width = cell(d)
            self.assertEqual(start, end)
            end = start+width
            self.assertEqual(COINS % width, 0)
            for x in (start, end-1):
                self.assertEqual((x+4095)//8192, d)
                for v in (0, width-1, width, COINS-1):
                    y, w = exchange(x, v)
                    self.assertEqual((y+4095)//8192, d)
                    self.assertTrue(0 <= w < COINS)
                    self.assertEqual(exchange(y, w), (x, v))
        self.assertEqual(end, Q)

    def test_lift_tail(self):
        # A short lift has at least 257 rejected words. Evaluate the exact
        # binomial tail independently of the exponential-moment proof.
        good = WORD // COINS * COINS
        self.assertLess(good, WORD)
        self.assertEqual(good % COINS, 0)
        short = sum(comb(1280, j)*(WORD-good)**j*good**(1280-j)
                    for j in range(257, 1281))
        self.assertLessEqual(short << 880, WORD**1280)

    def test_resource_arithmetic(self):
        attempts = reads = 1 << 128
        self.assertEqual(2*reads*attempts, 1 << 257)
        record = 38+1+1152+2420+832
        self.assertEqual(record, 4443)
        self.assertLess(attempts*8*record, 1 << 144)
        self.assertLess(1280*32+attempts*(1069*32+32*8), 1 << 144)
        allowance = Fraction(2, 1 << 880) + Fraction(3*attempts, 1 << 416)
        self.assertLessEqual(allowance, Fraction(1, 1 << 286))

    def test_raw_prefix(self):
        raw = bytes(64) + sum((i % 44) << (6*i) for i in range(1024)).to_bytes(768, "little")
        old = bytes(range(80))
        calls = []

        def table(key):
            calls.append(key)
            return b"X"*32

        for n in (0, 1, 31, 32, 33, 79, 80):
            self.assertEqual(prefix(False, raw, table, old, n), (b"X"*32+old[32:])[:n])
        self.assertEqual(calls, [raw]*7)
        calls.clear()
        for j in range(1024):
            invalid = bytes(64) + (44 << (6*j)).to_bytes(768, "little")
            self.assertEqual(prefix(False, invalid, table, old, 80), old)
        for flag, x in ((True, raw), (False, raw[:-1]), (False, raw+b"\0")):
            self.assertEqual(prefix(flag, x, table, old, 80), old)
        self.assertEqual(calls, [])

    def test_latest_release_and_strong_event(self):
        # All binary addresses and signatures. The log is newest first.
        for history in product(product(range(2), range(2)), repeat=3):
            base = (1, 0)
            prior = []
            effective = list(base)
            for address, sig in history:
                effective[address] = sig
                prior.insert(0, (address, sig))
                for j in range(2):
                    latest = next((s for loc, s in prior if loc == j), base[j])
                    self.assertEqual(latest, effective[j])
            # Signature freshness concerns the complete tagged packet,
            # even when the message has already appeared in the history.
            issued = {(tag, bytes([sig])) for tag, sig in history}
            for tag, sig in history:
                self.assertIn((tag, bytes([sig])), issued)
                self.assertEqual((tag, bytes([1-sig])) not in issued,
                                 (tag, 1-sig) not in history)


if __name__ == "__main__":
    unittest.main(verbosity=2)
