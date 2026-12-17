import BaselineComparison

/-! A time/success comparison for any common slope. Success is an
    advantage for the decision game. The numerical examples impose
    extra hypotheses. A security category does not imply such a slope. -/
namespace LatticePost.Baseline
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open FullColumn

open QuantumTarget

def weighted (w r t : Nat) := 3 * RoundedBridge.charge w r t + Strong.bill w r t

/-- The maximum variable surcharge is on trials. Local operations and
    outside reads cost less per reserved unit. Keep fixed costs explicit. -/
theorem variableCost (w r t : Nat) :
    2^26 * weighted w r t ≤
      (4*2^26 + 4*2^20 + 1120) * original w r t + 2^26 * (4*(2^26+2^27+2^24)) := by
  rw [weighted,RoundedBridge.charge,expandWork]
  unfold RoundedBridge.supplement Strong.bill Strong.reserve Strong.readPrice
    Strong.trialPrice Strong.finalPrice original
  omega

/-- 63/512 of a 2^128 reservation for a shared 2^128 ratio. -/
theorem sameRatio {w : Nat} (cost : original w r t ≤ 63*2^119) :
    131072 * weighted w r t ≤ 65535 * 2^128 := by
  have := variableCost w r t
  omega

/-- Sufficient common ratio at the full reservation, using the
    actual prices rather than rounding every charge to the ceiling. -/
theorem fullRatio {w : Nat} (cost : original w r t ≤ 2^128) :
    131072 * weighted w r t ≤ 65535 * (8*ceiling) := by
  have := variableCost w r t
  unfold ceiling
  omega

theorem arithmetic :
    1000*(8*ceiling) < 8126*2^128 ∧ 8*ceiling < 2^132 ∧
    2^124 < 63*2^119 ∧ 63*2^119 < 2^125 ∧
    2^128 < 2*weighted 0 0 (2^99) := by decide +kernel

private theorem underHalf {L v : Nat} {p : R} (pos : 0 < L)
    (risk : p ≤ Nat.cast v * (Nat.cast L : R)⁻¹ + eps R 39)
    (budget : 131072*v ≤ 65535*L) : 2*p < 1 := by
  have c := natLe (R := R) budget
  rw [Semiring.natCast_mul,Semiring.natCast_mul,← Semiring.ofNat_eq_natCast 131072,
    ← Semiring.ofNat_eq_natCast 65535] at c
  have h := OrderedRing.mul_le_mul_of_nonneg_right c (nonnegInv L)
  rw [Semiring.mul_assoc,Semiring.mul_assoc 65535,CommSemiring.mul_comm (Nat.cast L : R),
      cancelInv _ pos,Semiring.mul_one] at h
  have tiny' := tiny (R := R) (show 262144 ≤ 2^39 by decide +kernel)
  rw [← Semiring.ofNat_eq_natCast 262144] at tiny'
  have one : (0:R) < 1 := OrderedRing.zero_lt_one
  grind

variable (coins : Space X m) (aux : X → Aux) (machine : Machine b R)

def ratio (L : Nat) : Prop :=
  (∀ p c, c ≤ ceiling → machine.ordinary p c →
    keyOnly coins aux p ≤ Nat.cast c * (Nat.cast L : R)⁻¹) ∧
  (∀ p c, c ≤ ceiling → machine.decision p c →
    mlwe p ≤ Nat.cast c * (Nat.cast L : R)⁻¹) ∧
  (∀ p c, c ≤ ceiling → machine.matrix p c →
    msis p ≤ Nat.cast c * (Nat.cast L : R)⁻¹)

variable (g : Wire.Strategy b R r t) {w L : Nat}
theorem transfer (pos : 0 < coins.xs.length) (cost : original w r t ≤ 2^128)
    (ideal : DigestEstimate coins aux g) (paid : realizable coins aux g machine w)
    (bounds : ratio coins aux machine L) :
    Strong.success coins aux g ≤ Nat.cast (weighted w r t) * (Nat.cast L : R)⁻¹ + eps R 39 := by
  have cmp := comparison coins aux g pos cost ideal
  have o := bounds.1 _ _ (RoundedBridge.fitsBudget cost) paid.1
  have d := bounds.2.1 _ _ (RoundedBridge.fitsBudget cost) paid.2.1
  have s := bounds.2.2 _ _ (Strong.cost cost).1 paid.2.2
  rw [weighted,Semiring.natCast_add,Semiring.natCast_mul,← Semiring.ofNat_eq_natCast 3]
  grind

theorem work128 (pos : 0 < coins.xs.length) (cost : original w r t ≤ 2^128)
    (ideal : DigestEstimate coins aux g) (paid : realizable coins aux g machine w)
    (bounds : ratio coins aux machine (8*ceiling)) :
    2 * Strong.success coins aux g < 1 :=
  underHalf (by decide +kernel) (transfer coins aux machine g pos cost ideal paid bounds)
    (fullRatio cost)

theorem common128 (pos : 0 < coins.xs.length) (cost : original w r t ≤ 63*2^119)
    (ideal : DigestEstimate coins aux g) (paid : realizable coins aux g machine w)
    (bounds : ratio coins aux machine (2^128)) :
    2 * Strong.success coins aux g < 1 :=
  underHalf (by decide +kernel) (transfer coins aux machine g pos (by omega) ideal paid bounds)
    (sameRatio cost)

#print axioms variableCost
#print axioms sameRatio
#print axioms fullRatio
#print axioms arithmetic
#print axioms transfer
#print axioms work128
#print axioms common128
end
end LatticePost.Baseline
