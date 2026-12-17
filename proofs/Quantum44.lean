import QuantumGame44
import QuantumCertificate

/-! Two-sided replacement of the ML-DSA-44 signing interface. Every path
has at most 2^128 attempts and 2^129 reads plus attempts. The entire
measurement and any verification reads must occur inside the tree. -/

namespace LatticePost.Sign44.Coherent
open Lean.Grind PointMass Classical Hidden
open Adaptive (Fractions)
noncomputable section
attribute [local instance] Semiring.natCast

set_option exponentiation.threshold 5000
def scale := (2^1009 : Nat)
def limit := (2^129 : Nat)

theorem arithmetic :
    8 * scale^2 * (limit+1)^2 ≤ 2^2280 ∧
    2^128 * 2 * 2^880 = scale ∧ 0 < scale := by decide +kernel

section
variable {R : Type} [CommRing R] [LinearOrder R] [OrderedRing R] [Fractions R]

private theorem clear {a m d : Nat} (eq : a*m = d) (pos : 0 < d) (hm : 0 < m)
    {x : R} (le : Nat.cast d * x ≤ Nat.cast a) : x ≤ Fractions.inv m := by
  have r := OrderedRing.mul_le_mul_of_nonneg_left le (Fractions.pos d)
  rw [← Semiring.mul_assoc,Fractions.cancel d pos,Semiring.one_mul] at r
  have ca : (Nat.cast a : R) * Nat.cast m = Nat.cast d := by
    rw [← Semiring.natCast_mul,eq]
  have step : (Fractions.inv d : R) * Nat.cast a =
      Fractions.inv d * (Nat.cast a * Nat.cast m) * Fractions.inv m := by
    have s (p q e f : R) : p * (q*e) * f = p*q*(f*e) := by grind
    rw [s,Fractions.cancel _ hm,Semiring.mul_one]
  rw [step,ca,Fractions.cancel d pos,Semiring.one_mul] at r
  exact r

theorem allocate {x : R}
    (le : Nat.cast scale * x ≤ allowance limit (2^128) (Nat.cast scale)) :
    x ≤ Fractions.inv (2^880) := by
  have cap := natLe (R := R) arithmetic.1
  rw [Semiring.natCast_mul,Semiring.natCast_mul,Semiring.natCast_pow,Semiring.natCast_pow,
      ← Semiring.ofNat_eq_natCast 8] at cap
  have r := OrderedRing.mul_le_mul_of_nonneg_right cap (Fractions.pos (2^2280))
  rw [CommSemiring.mul_comm (Nat.cast (2^2280 : Nat) : R),
      Fractions.cancel _ (by decide +kernel)] at r
  apply clear arithmetic.2.1 arithmetic.2.2 (Nat.pow_pos (by decide))
  refine Preorder.le_trans le ?_
  unfold allowance
  rw [Semiring.natCast_mul,← Semiring.ofNat_eq_natCast 2]
  apply OrderedRing.mul_le_mul_of_nonneg_left _ (natPos _)
  exact Preorder.le_trans (OrderedAdd.add_le_add (Preorder.le_refl _) r) (by grind)
end

/-- A complete comparison of the two signing interfaces for finite
    adaptive tests, with no query to either table outside the tree. -/
theorem signingSimulation {I R : Type} {n : Nat} [Field R] [LinearOrder R] [OrderedRing R]
    {b : Space I n} (sk : Matrix → Secrets) (f : Matrix → Expand)
    (tree : Matrix → PlayQ b R) (fit : ∀ a, FitsQ (limit+1) 1 (2^128) (tree a))
    (u : Matrix → I → R) (norm : ∀ a, energy (coords b) (u a) ≤ 1) :
    let realScore := experiment (actual sk f) tree u
    let simScore := experiment (ideal (relationKey sk) f) tree u
    realScore - simScore ≤ (Nat.cast (2^880 : Nat) : R)⁻¹ ∧
    simScore - realScore ≤ (Nat.cast (2^880 : Nat) : R)⁻¹ := by
  have h := simulation sk f tree fit u norm (Nat.cast scale) (natPos _)
  exact ⟨allocate h.1,allocate h.2⟩

#print axioms arithmetic
#print axioms signingSimulation
end
end LatticePost.Sign44.Coherent
