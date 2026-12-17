import QuantumSimulation

/-!
Instantiate the finite game over ordered fields and apply the documented
budgets. The conclusion is a bound on the signing replacement only.
-/
namespace LatticePost.Adaptive
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform
noncomputable section
attribute [local instance] Semiring.natCast

section
variable {R : Type} [Field R] [LinearOrder R] [OrderedRing R]

theorem castNotZero (n : Nat) (h : 0 < n) : (Nat.cast n : R) ≠ 0 := by
  have a := natLe (R := R) (show 1 ≤ n from h)
  rw [Semiring.natCast_one] at a
  exact Ne.symm (Preorder.ne_of_lt (Preorder.lt_of_lt_of_le OrderedRing.zero_lt_one a))

instance fieldFractions : Fractions R where
  inv n := (Nat.cast n : R)⁻¹
  cancel n h := Field.inv_mul_cancel (castNotZero n h)
  pos := by
    intro n
    cases n with
    | zero => rw [Semiring.natCast_zero,Field.inv_zero]; exact Preorder.le_refl _
    | succ n =>
      rcases LinearOrder.le_total (0 : R) (Nat.cast (n+1) : R)⁻¹ with a|a
      · exact a
      · have bad := OrderedRing.mul_nonpos_of_nonpos_of_nonneg a (natPos (n+1))
        rw [Field.inv_mul_cancel (castNotZero _ (Nat.succ_pos _))] at bad
        have zero : (0:R) < 1 := OrderedRing.zero_lt_one
        grind
end

set_option exponentiation.threshold 5000
def scale := (2^1023 : Nat)
def limit := (2^125 + 2^104 : Nat)

theorem arithmetic :
    8 * scale^2 * (limit+1)^2 ≤ 2^2301 ∧
    2^104 * 2 * 2^918 = scale ∧ 0 < scale := by decide +kernel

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
    (le : Nat.cast scale * x ≤ allowance limit (2^104) (Nat.cast scale)) :
    x ≤ Fractions.inv (2^918) := by
  have cap := natLe (R := R) arithmetic.1
  rw [Semiring.natCast_mul,Semiring.natCast_mul,Semiring.natCast_pow,Semiring.natCast_pow,
      ← Semiring.ofNat_eq_natCast 8] at cap
  have r := OrderedRing.mul_le_mul_of_nonneg_right cap (Fractions.pos (2^2301))
  rw [CommSemiring.mul_comm (Nat.cast (2^2301 : Nat) : R),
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
    (tree : Matrix → PlayQ b R) (fit : ∀ a, FitsQ (limit+1) 1 (2^104) (tree a))
    (u : Matrix → I → R) (norm : ∀ a, energy (coords b) (u a) ≤ 1) :
    let realScore := experiment (actual sk f) tree u
    let simScore := experiment (ideal (relationKey sk) f) tree u
    realScore - simScore ≤ (Nat.cast (2^918 : Nat) : R)⁻¹ ∧
    simScore - realScore ≤ (Nat.cast (2^918 : Nat) : R)⁻¹ := by
  have h := simulation sk f tree fit u norm (Nat.cast scale) (natPos _)
  exact ⟨allocate h.1,allocate h.2⟩

#print axioms fieldFractions
#print axioms arithmetic
#print axioms signingSimulation
end
end LatticePost.Adaptive
