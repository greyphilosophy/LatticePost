import StrongPlayer

/-! Security envelopes for the strong game. The predicates for realizable
    algorithms have to charge for all preparation, draws, gates and memory.
    No cryptographic hardness hypothesis is proved by the arithmetic. -/
namespace LatticePost.Strong
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

open FullColumn QuantumTarget

variable (coins : Space X m) (aux : X → Aux) (g : Wire.Strategy b R r t)
variable {w : Nat}
variable (paidM : MatrixPlayer b R → Nat → Prop)

def MatrixSecure (limit : Nat) : Prop :=
  ∀ p u, u ≤ limit → paidM p u → 16 * matrixScore p ≤ 1

variable (paidO : RoundedBridge.Reader b R X → Nat → Prop)
variable (paidD : Player b R X Submission → Nat → Prop)

/-- Example separate limits of 1/8 on ordinary wins and the one-run
    decision gap, and 1/16 on the systematic Module-SIS client. -/
theorem work128 (pos : 0 < coins.xs.length) (budget : original w r t ≤ 2^128)
    (ideal : DigestEstimate coins aux g)
    (runO : paidO (RoundedBridge.publicReader aux g) (RoundedBridge.charge w r t))
    (runD : paidD (FullColumn.compile aux g) (RoundedBridge.charge w r t))
    (runM : paidM (matrixClient coins aux g) (bill w r t))
    (ordinaryOK : ∀ p u, u ≤ ceiling → paidO p u → 8 * RoundedBridge.ordinaryScore coins aux p ≤ 1)
    (testOK : ∀ p u, u ≤ ceiling → paidD p u → 8 * RoundedBridge.gap coins aux p ≤ 1)
    (matrixOK : MatrixSecure paidM ceiling) :
    2 * success coins aux g < 1 := by
  obtain ⟨readyO,readyM,_⟩ := rounded coins aux g pos budget ideal
  have ho := ordinaryOK _ _ readyO runO
  have hd := testOK _ _ readyO runD
  have hm := matrixOK _ _ readyM runM
  rw [scoreEq] at hm
  apply below coins aux g pos budget ideal
  unfold ordinaryRate decisionRate
  grind

variable (paidTest : Player b R X Check → Nat → Prop)
variable (paidP : Player b R X (Option Offer) → Nat → Prop)

/-- An alternative using only the three lattice games. The uniform
    digest estimate is separate from the structured one. -/
theorem direct128 (pos : 0 < coins.xs.length) (budget : original w r t ≤ 2^128)
    (ideal : DirectWork.UniformDigest coins aux g)
    (runD : paidTest (DirectWork.decision aux g) (DirectWork.cost .decision w r t))
    (runP : paidP (DirectWork.target aux g) (DirectWork.cost .target w r t))
    (runM : paidM (matrixClient coins aux g) (bill w r t))
    (testOK : ∀ p u, u ≤ ceiling → paidTest p u → 16 * DirectWork.distinguish coins p ≤ 3)
    (targetOK : ∀ p u, u ≤ ceiling → paidP p u → 16 * DirectWork.succeed coins aux p ≤ 3)
    (matrixOK : MatrixSecure paidM ceiling) :
    2 * success coins aux g < 1 := by
  obtain ⟨cd,cp,cm,cmp⟩ := direct coins aux g pos budget ideal
  have hd := testOK _ _ cd runD
  have hp := targetOK _ _ cp runP
  have hm := matrixOK _ _ cm runM
  rw [scoreEq] at hm
  exact belowHalf (by decide +kernel) cmp (by grind)

/-- A hypothetical sensitivity calculation at the individual client
    budgets. This is a lower bound on the derived ordinary score. -/
theorem relative (pos : 0 < coins.xs.length) (budget : original w r t ≤ 2^128)
    (ideal : DigestEstimate coins aux g)
    (wins : 1 ≤ 2 * success coins aux g)
    (test : 256 * decisionRate coins aux g ≤ 1)
    (relation : 256 * matrixScore (matrixClient coins aux g) ≤ 1) :
    31 < 64 * ordinaryRate coins aux g := by
  rw [scoreEq] at relation
  have cmp := (rounded coins aux g pos budget ideal).2.2
  have le := natLe (R := R) (show 512 ≤ 2^39 by decide +kernel)
  have p := OrderedRing.mul_le_mul_of_nonneg_left le (nonnegInv (2^39))
  rw [cancelInv _ (Nat.pow_pos (by decide)),← Semiring.ofNat_eq_natCast 512] at p
  change eps R 39 * 512 ≤ 1 at p
  have h : (0:R) < 1 := OrderedRing.zero_lt_one
  grind

theorem keyOnly (pos : 0 < coins.xs.length) (g₀ : Wire.Strategy b R r 0) :
    success coins aux g₀ ≤ ordinaryRate coins aux g₀ + setupLoss R (2*r) := by
  rw [noAttempts]
  exact RoundedBridge.withoutAttempts coins aux pos g₀

#print axioms work128
#print axioms direct128
#print axioms relative
#print axioms keyOnly
end
end LatticePost.Strong
