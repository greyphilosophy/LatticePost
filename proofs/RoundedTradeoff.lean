import RoundedFilter

/-! Four independent initializations cost up to four full budgets.
    Only the decision test needs restarts. -/
namespace LatticePost.RoundedBridge
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open FullColumn

open QuantumTarget
variable (coins : Space X m) (aux : X → Aux) (g : Wire.Strategy b R r t)
variable {w : Nat}

theorem filteredWitness (pos : 0 < coins.xs.length) (budget : original w r t ≤ 2^128)
    (ideal : DigestEstimate coins aux g) :
    4 * charge w r t ≤ 4 * ceiling ∧
    256 * wireSuccess coins aux g ≤
      256 * fourGap coins aux (FullColumn.compile aux g) + 27 +
      768 * ordinaryScore coins aux (publicReader aux g) + 256 * eps R 39 := by
  refine ⟨Nat.mul_le_mul_left 4 (fitsBudget budget),?_⟩
  rw [ordinaryEq]
  unfold publicReader
  have h := (FullColumn.witness128 coins aux g pos budget ideal).2
  have f := fourTransfer coins aux (FullColumn.compile aux g) pos
  grind

variable (paidO : Reader b R X → Nat → Prop)
variable (paidFour : Player b R X → Nat → Prop)

theorem filtered128 (pos : 0 < coins.xs.length) (budget : original w r t ≤ 2^128)
    (ideal : DigestEstimate coins aux g)
    (runO : paidO (publicReader aux g) (charge w r t))
    (runFour : paidFour (FullColumn.compile aux g) (4 * charge w r t))
    (ordinaryOK : ∀ p u, u ≤ ceiling → paidO p u → 64 * ordinaryScore coins aux p ≤ 1)
    (decisionOK : ∀ p u, u ≤ 4 * ceiling → paidFour p u → 32 * fourGap coins aux p ≤ 9) :
    2 * wireSuccess coins aux g < 1 := by
  have ho := ordinaryOK _ _ (fitsBudget budget) runO
  have hd := decisionOK _ _ (Nat.mul_le_mul_left 4 (fitsBudget budget)) runFour
  have f := fourTransfer coins aux (FullColumn.compile aux g) pos
  rw [ordinaryEq] at ho
  unfold publicReader at ho
  exact belowHalf (by decide +kernel) (FullColumn.witness128 coins aux g pos budget ideal).2
    (by grind)

#print axioms filteredWitness
#print axioms filtered128
end
end LatticePost.RoundedBridge
