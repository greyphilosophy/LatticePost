import FullColumnWork

/-! Two distinct 128-bit statements. All computational assumptions and
    the bridge from abstract schedules to an implementation are arguments.
    No security levels or runtime claims are axioms. -/
namespace LatticePost.FullColumn
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

open QuantumTarget
variable (coins : Space X m) (aux : X → Aux) (g : Wire.Strategy b R r t)
variable {w : Nat}

/-- The reduction itself. This implication needs no bound on lattice
    hardness or on ordinary verification security. -/
theorem witness128 (pos : 0 < coins.xs.length) (cost : original w r t ≤ 2^128)
    (digestOK : DigestEstimate coins aux g) :
    Scheduled w ceiling (compile aux g) r t ∧
    wireSuccess coins aux g ≤ score coins aux (compile aux g) + eps R 39 := by
  obtain ⟨hr,ht,hc,_⟩ := room w cost
  exact ⟨scheduled aux g hc, FullColumn.comparison coins aux g pos hr ht
    (by decide +kernel) (by decide +kernel) digestOK arithmetic.1⟩

private theorem belowHalf {v f : R} {k : Nat} (size : 32 ≤ 2^k)
    (cmp : v ≤ f + eps R k) (bound : 16*f ≤ 7) : 2*v < 1 := by
  have le := natLe (R := R) size
  have p := OrderedRing.mul_le_mul_of_nonneg_left le (nonnegInv (2^k))
  rw [cancelInv _ (Nat.pow_pos (by decide)),← Semiring.ofNat_eq_natCast 32] at p
  unfold eps at cmp
  have h : (0:R) < 1 := OrderedRing.zero_lt_one
  grind

/- An external machine model decides which players have realizations
    within a specified budget. In particular this must constrain state
    preparation, auxiliary table access, local gates and memory. -/
variable (realized : Player b R X → Nat → Prop)

def SecureThrough (limit : Nat) : Prop :=
  ∀ (p : Player b R X) (u : Nat), u ≤ limit → realized p u → 16 * score coins aux p ≤ 7

theorem work128 (pos : 0 < coins.xs.length) (cost : original w r t ≤ 2^128)
    (digestOK : DigestEstimate coins aux g)
    (implementation : realized (compile aux g) (charged w r t))
    (secure : SecureThrough coins aux realized ceiling) :
    2 * wireSuccess coins aux g < 1 := by
  have budget := (room w cost).2.2.1
  exact belowHalf (by decide +kernel) (witness128 coins aux g pos cost digestOK).2
    (secure _ _ budget implementation)

/-- Sensitivity to charging the attacker only 32 units per raw read,
    with an independent cap on trials. The reduction keeps its prices. -/
theorem cheaperReads (pos : 0 < coins.xs.length) (cost : w + 32*r ≤ 2^128) (ht : t ≤ 2^104)
    (digestOK : DigestEstimate coins aux g)
    (implementation : realized (compile aux g) (charged w r t))
    (secure : SecureThrough coins aux realized (2^146)) :
    Scheduled w (2^146) (compile aux g) r t ∧ 2 * wireSuccess coins aux g < 1 := by
  have hr : r ≤ 2^123 := by omega
  have budget := Nat.le_of_lt (loose w (by omega) hr ht)
  have cmp := FullColumn.comparison coins aux g pos hr ht (by decide +kernel)
    (Nat.le_refl _) digestOK arithmetic.2.1
  exact ⟨scheduled aux g budget,belowHalf (by decide +kernel) cmp
    (secure _ _ budget implementation)⟩

/-- A separate small-probability statement at a smaller read cap. -/
theorem probability128 (pos : 0 < coins.xs.length) (hr : r ≤ 2^59) (ht : t ≤ 2^104)
    (digestOK : DigestEstimate coins aux g)
    (secure : score coins aux (compile aux g) ≤ 31 * eps R 133) :
    wireSuccess coins aux g ≤ eps R 128 := by
  have cmp := FullColumn.comparison coins aux g pos hr ht (by decide +kernel)
    (Nat.le_refl _) digestOK arithmetic.2.2
  have scale : 32 * eps R 133 = eps R 128 := by
    have a := cancelInv (R := R) (2^133) (by decide +kernel)
    have c := cancelInv (R := R) (2^128) (by decide +kernel)
    have aux (x y z : R) (h : x * (32*y) = 1) (j : z*y = 1) : 32*x = z := by
      rw [show 32*x = z*(x*(32*y)) from by rw [show z*(x*(32*y)) = (z*y)*(32*x) by grind,j,Semiring.one_mul],
        h,Semiring.mul_one]
    have h : (32:R) * Nat.cast (2^128 : Nat) = Nat.cast (2^133 : Nat) := by
      rw [Semiring.ofNat_eq_natCast 32,← Semiring.natCast_mul]
    exact aux _ _ _ (by rw [h]; exact a) c
  grind

#print axioms witness128
#print axioms work128
#print axioms cheaperReads
#print axioms probability128
end
end LatticePost.FullColumn
