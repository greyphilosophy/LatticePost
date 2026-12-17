import RoundedMoments

/-! An alternative decision test. Accept on success of the given-column
    run and failure of three independent lifted runs, all with the same
    public inputs and original, read-only oracle. -/
namespace LatticePost.RoundedBridge
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open FullColumn

variable (coins : Space X m) (aux : X → Aux) (p : Player b R X)

def four (a : Matrix) (col : Relation) :=
  avg (backgrounds coins).xs fun z => avg tables.xs fun h => filtered aux p z h a col

def fourGap := advantage (four coins aux p)

theorem uniformBound (pos : 0 < coins.xs.length) :
    256 * uniform (four coins aux p) ≤ 27 := by
  have nz : 0 < (backgrounds coins).xs.length :=
    prodPos _ _ pos (prodPos _ _ posPads posContext)
  have each (a : Matrix) : 256 * avg Ordinary.columns.xs (four coins aux p a) ≤ 27 := by
    have per (z : Settings X) : 256 * (avg Ordinary.columns.xs fun col =>
        avg tables.xs fun h => filtered aux p z h a col) ≤ 27 := by
      rw [avgSwap,← avgMul]
      have step := avgLe tables.xs (fun h => noise aux p z h a)
      rw [avgConst _ oracleCount] at step
      exact step
    unfold four
    rw [avgSwap,← avgMul]
    have step := avgLe (backgrounds coins).xs per
    rw [avgConst _ nz] at step
    exact step
  have h := avgLe setups.xs each
  rw [avgConst _ setupCount,avgMul] at h
  exact h

private theorem atKey (z : Settings X) (a : Matrix) (col : Relation) :
    atFull aux p z a col ≤
    (avg tables.xs fun h => filtered aux p z h a col) +
      3 * atPublic aux (lift p) z a (Ordinary.compress col) := by
  have le := avgLe tables.xs fun h => splitBound _ _ (xRange aux p z h a col)
    (yRange aux p z h a (Ordinary.compress col))
  rw [avgAdd,avgMul] at le
  rw [resample]
  unfold y at le
  rw [avgSwap tables.xs Ordinary.coins.xs] at le
  exact le

theorem structuredBound :
    score coins aux p ≤ structured (four coins aux p) + 3 * publicScore coins aux (lift p) := by
  have h := avgLe (backgrounds coins).xs fun z =>
    avgLe (tuples 2816 9).xs fun sk => avgLe setups.xs fun a =>
      atKey aux p z a (Recovery.sampleRelation a sk)
  simp only [avgAdd,avgMul] at h
  have eq : structured (four coins aux p) = avg (backgrounds coins).xs fun z =>
      structured fun a col => avg tables.xs fun h => filtered aux p z h a col := by
    unfold structured four
    rw [avgSwap (backgrounds coins).xs]
    apply congrArg (avg (tuples 2816 9).xs)
    funext sk
    exact avgSwap _ _ _
  rw [eq]
  exact h

theorem fourTransfer (pos : 0 < coins.xs.length) :
    256 * score coins aux p ≤
      256 * fourGap coins aux p + 27 + 768 * seededScore coins aux (lift p) := by
  rw [same]
  have h := structuredBound coins aux p
  have u := uniformBound coins aux p pos
  have d := advantageBound (four coins aux p)
  unfold fourGap
  grind

#print axioms uniformBound
#print axioms structuredBound
#print axioms fourTransfer
end
end LatticePost.RoundedBridge
