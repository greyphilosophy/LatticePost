import RoundedReader

/-! Exact accounting of the full column's benefit to any submitted
    reader. Average over backgrounds before taking the decision gap. -/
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

def test (a : Matrix) (col : Relation) :=
  avg (backgrounds coins).xs fun z => paired aux p z a col

def gap := advantage (test coins aux p)

private theorem mean {Y : Type} {ys : List Y} (pos : 0 < ys.length) {f s u : Y → R}
    (eq : ∀ i, 2*f i = 1 + s i - u i) :
    2 * avg ys f = 1 + avg ys s - avg ys u := by
  rw [← avgMul]
  simp only [eq,avgSub,avgAdd,avgConst _ pos]

private theorem uniformAt (z : Settings X) (a : Matrix) :
    2 * avg Ordinary.columns.xs (paired aux p z a) = 1 := by
  have h := mean columnCount (pointwise aux p z a)
  rw [uniformRow] at h
  grind

theorem fair (pos : 0 < coins.xs.length) : 2 * uniform (test coins aux p) = 1 := by
  have nz : 0 < (backgrounds coins).xs.length :=
    prodPos _ _ pos (prodPos _ _ posPads posContext)
  unfold uniform test
  have eq (a : Matrix) : 2 * (avg Ordinary.columns.xs fun col =>
      avg (backgrounds coins).xs fun z => paired aux p z a col) = 1 := by
    rw [avgSwap,← avgMul]
    simp only [uniformAt,avgConst _ nz]
  rw [← avgMul]
  simp only [eq,avgConst _ setupCount]

theorem structuredBias (pos : 0 < coins.xs.length) :
    2 * structured (test coins aux p) =
      1 + score coins aux p - publicScore coins aux (lift p) := by
  have nz : 0 < (backgrounds coins).xs.length :=
    prodPos _ _ pos (prodPos _ _ posPads posContext)
  have eq : structured (test coins aux p) =
      avg (backgrounds coins).xs (fun z => structured (paired aux p z)) := by
    unfold structured test
    rw [avgSwap (backgrounds coins).xs]
    apply congrArg (avg (tuples 2816 9).xs)
    funext x
    exact avgSwap _ _ _
  rw [eq]
  exact mean nz fun z => mean secretCount fun x => mean setupCount fun a =>
    pointwise aux p z a (Recovery.sampleRelation a x)

theorem signed (pos : 0 < coins.xs.length) :
    score coins aux p - publicScore coins aux (lift p) =
      2 * (structured (test coins aux p) - uniform (test coins aux p)) := by
  have := fair coins aux p pos
  have := structuredBias coins aux p pos
  grind

theorem exactGap (pos : 0 < coins.xs.length) :
    let delta := score coins aux p - publicScore coins aux (lift p)
    2 * gap coins aux p = if 0 ≤ delta then delta else -delta := by
  dsimp only
  rw [signed coins aux p pos]
  unfold gap advantage
  dsimp only
  split <;> split <;> grind

theorem transfer (pos : 0 < coins.xs.length) :
    score coins aux p ≤ publicScore coins aux (lift p) + 2 * gap coins aux p := by
  have h := signed coins aux p pos
  have step := advantageBound (test coins aux p)
  unfold gap
  grind

#print axioms fair
#print axioms structuredBias
#print axioms signed
#print axioms exactGap
#print axioms transfer
end
end LatticePost.RoundedBridge
