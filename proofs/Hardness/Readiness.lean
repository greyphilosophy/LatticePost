import Hardness.Counter
import BaselineReady
namespace LatticePost.Barrier
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded Stream Wire
noncomputable section
set_option exponentiation.threshold 66000
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
attribute [local instance] Semiring.natCast
/-! Reuse the baseline failure bound for the original finite raw setup. -/
variable {R : Type} [Field R] [LinearOrder R] [OrderedRing R]

def overhead : R :=
  30 * (Nat.cast (2^582 : Nat) : R)⁻¹ + 11 * (Nat.cast (2^280 : Nat) : R)⁻¹


private theorem timesInv {k j : Nat} (hj : 0 < j) (l : k ≤ j) :
    (Nat.cast k : R) * (Nat.cast j : R)⁻¹ ≤ 1 := by
  rw [CommRing.mul_comm, ← cancelInv (R := R) j hj]
  exact OrderedRing.mul_le_mul_of_nonneg_left (natLe l) (nonnegInv j)

private theorem combine {x y d : R} (a : d*x ≤ 1) (b : d*y ≤ 1) :
    d * (30*x + 11*y) ≤ 41 := by grind

theorem scaledOverhead : (Nat.cast (2^280 : Nat) : R) * overhead ≤ 41 :=
  combine (timesInv (by decide +kernel) (by decide +kernel))
    (timesInv (by decide +kernel) (by decide +kernel))

theorem smallOverhead : (128:R) * overhead ≤ 41 := by
  rw [Semiring.ofNat_eq_natCast 128]
  exact combine (timesInv (by decide +kernel) (by decide +kernel))
    (timesInv (by decide +kernel) (by decide +kernel))

#print axioms scaledOverhead
end
end LatticePost.Barrier
