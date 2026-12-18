#!/bin/sh
# Emit one standard Lean module. Re-elaborate the adaptive game against
# Sign44's own spaces and transitions, keeping the shared proof bodies.
# Run from proofs/. There is no extra trusted elaborator or build cache.
set -eu
cat <<'LEAN'
import Peak44
import QuantumCertificate

namespace LatticePost.Sign44.Coherent
open Lean.Grind PointMass Classical Hidden
open ClassicalGame (Rules fresh send real Atom)
open Adaptive (Fractions avg avgLe avgConst avgZero avgAdd avgMul avgSub avgSum avgSwap
  rearrange sumPos productSum)

def addresses := product (tuples 64 256) (tuples 1024 44)

theorem seedCount : 0 < seeds.xs.length := by
  rw [seeds.size]
  exact Nat.pow_pos (by decide)

set_option exponentiation.threshold 8000 in
theorem setupCount : 0 < setups.xs.length := by
  rw [setups.size]
  exact Nat.pow_pos (by decide)

theorem oracleCount : 0 < tables.xs.length := by rw [tables.size]; exact tablePositive

LEAN

for part in Potential Layers Play Tail Switch History Adaptive Simulation; do
    printf '\n-- Quantum%s.lean\n' "$part"
    sed -e '/^import /d' \
        -e 's/^namespace LatticePost\.Adaptive$/section/' \
        -e 's/^end LatticePost\.Adaptive$/end/' \
        -e '/^open Lean.Grind PointMass Classical Hidden ClassicalGame Transform$/d' \
        -e 's/sumSub/Adaptive.sumSub/g' \
        -e 's/Wide\./Sign44./g' \
        -e 's/2\^2301/2^2280/g' "Quantum$part.lean"
done
# Reuse the one-bit verification read so the final hash query is charged.
sed -e '/^import /d' \
    -e 's/^namespace LatticePost\.QuantumForgery$/namespace Flag/' \
    -e 's/^end LatticePost\.QuantumForgery$/end Flag/' \
    -e '/^open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive$/d' \
    -e 's/Adaptive\.gate/Coherent.gate/g' \
    -e 's/Adaptive\.play/Coherent.play/g' \
    -e 's/Wide\./Sign44./g' \
    -e 's/,lookup,/,Hidden.lookup,/g' QuantumFlag.lean
printf '\nend LatticePost.Sign44.Coherent\n'
