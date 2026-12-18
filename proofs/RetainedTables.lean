import FiniteCompletion65

/-! Combine the tighter all-entry shortage counts with the two word
    populations. The retained fraction includes every unused mask. -/
namespace LatticePost.Completion
open PointMass (total bit constant Space)
open Classical
noncomputable section
set_option exponentiation.threshold 90000

theorem Mode44.tighter {n : Nat} (es : Space Mode44.IndexTable n)
    (signs : Mode44.SignsTable) :
    es.xs.length * (2^275-1) ≤ Mode44.usableTables es signs * 2^275 := by
  let bad := fun e : Mode44.IndexTable =>
    Reference.Setup.indicator (¬Mode44.completeTable signs e)
  have sum : Mode44.usableTables es signs + total es.xs bad = es.xs.length := by
    rw [Mode44.usableTables,← PointMass.plus,← Nat.mul_one es.xs.length,← constant]
    apply congrArg (total es.xs)
    funext e
    by_cases ok : Mode44.completeTable signs e <;>
      simp [bad,bit,Reference.Setup.indicator,ok]
  have tail : total es.xs bad * 2^275 ≤ es.xs.length := by
    rw [es.size]
    exact Reference.Expansion.all44 es signs
  omega

theorem retainProduct {U E K M b d : Nat}
    (table : E*(b-1) ≤ U*b) (mask : M*(d-1) ≤ K*d) (t : Nat) :
    (E*M^t)*((b-1)*(d-1)^t) ≤ (U*K^t)*(b*d^t) := by
  have h := Nat.mul_le_mul table (Nat.pow_le_pow_left mask t)
  rw [Nat.mul_pow,Nat.mul_pow] at h
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

theorem Mode44.retainedFraction {n : Nat} (es : Space Mode44.IndexTable n)
    (signs : Mode44.SignsTable) (i : Sign44.Profile) (t : Nat) :
    (es.xs.length*Sign44.maskTapes.xs.length^t)*((2^275-1)*(2^416-1)^t) ≤
      (Mode44.usableTables es signs * Mode44.kept i ^ t)*(2^275*(2^416)^t) :=
  retainProduct (Mode44.tighter es signs) (Mode44.retained i) t

theorem Mode65.retainedFraction {n : Nat} (es : Space Mode65.IndexTable n)
    (aux : Stream.Aux) (i : Wide.Index) (t : Nat) :
    (es.xs.length*Stream.maskTapes.xs.length^t)*((2^41-1)*(2^309-1)^t) ≤
      (Mode65.usableTables es aux * Mode65.kept i ^ t)*(2^41*(2^309)^t) :=
  retainProduct (Mode65.tableFraction es aux) (Mode65.retained i) t

#print axioms Mode44.tighter
#print axioms Mode44.retainedFraction
#print axioms Mode65.retainedFraction
end
end LatticePost.Completion
