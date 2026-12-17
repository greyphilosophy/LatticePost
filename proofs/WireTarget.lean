import QuantumTargetReader
import WireComparison

/-! One full-column Module-LWE decision experiment. Its gap is taken
    after sampling all independent settings. No paired test is needed. -/
namespace LatticePost.QuantumTarget
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n k : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

variable {q t : Nat} (xs : List X) (env : X → Case b R q t)

def test (a : Matrix) (col : Relation) := avg xs fun x => fullScore (env x) a col

theorem structuredMean :
    structured (test xs env) = avg xs (fun x => structured (fullScore (env x))) := by
  unfold structured test
  rw [avgSwap xs]
  apply congrArg (avg (tuples 2816 9).xs)
  funext sk
  exact avgSwap _ _ _

theorem uniformMean :
    uniform (test xs env) = avg xs (fun x => uniform (fullScore (env x))) := by
  unfold uniform test
  rw [avgSwap xs]
  apply congrArg (avg setups.xs)
  funext a
  exact avgSwap _ _ _

private theorem combine {real yes no target coll gap loss : R}
    (h : real ≤ yes + loss) (u : no = target + coll) (d : yes - no ≤ gap) :
    real ≤ target + gap + coll + loss := by grind

theorem averaged (nonempty : 0 < xs.length) (hq : q ≤ 2^125) (ht : t ≤ 2^104) :
    (avg xs fun x => lp (env x)) ≤
      (avg xs fun x => uniform (score (env x))) + advantage (test xs env) +
      (avg xs fun x => uniform (collisionScore (env x))) + (Nat.cast (2^918 : Nat) : R)⁻¹ := by
  have sim := avgLe xs (fun x => replacement (env x) hq ht)
  rw [avgAdd,avgConst _ nonempty,← structuredMean] at sim
  have partition : uniform (test xs env) = (avg xs fun x => uniform (score (env x))) +
      (avg xs fun x => uniform (pairScore (env x))) := by
    rw [uniformMean,← avgAdd]
    exact congrArg (avg xs) (funext fun x => split (env x))
  have h := combine sim partition (advantageBound (test xs env))
  exact Preorder.le_trans h (OrderedAdd.add_le_add
    (OrderedAdd.add_le_add (Preorder.le_refl _) (avgLe xs fun x => collisionBound (env x)))
    (Preorder.le_refl _))

open Stream Seeded
variable {m r : Nat} (coins : Space X m) (aux : X → Aux) (g : Wire.Strategy b R r t)

def targetScore := avg (backgrounds coins).xs fun z =>
  uniform (score (environment aux (Wire.compileWire g) z))

def decisionGap := advantage (test (backgrounds coins).xs (environment aux (Wire.compileWire g)))

def wireSuccess := avg coins.xs fun x => Wire.success (aux x) g

/-- This cap includes the final verification. The hidden setup charge
    is kept explicit so the caller can choose either probability regime. -/
theorem raw (pos : 0 < coins.xs.length) (hq : 3*r+1 ≤ 2^125) (ht : t ≤ 2^104) :
    wireSuccess coins aux g ≤ targetScore coins aux g + decisionGap coins aux g +
      digestPairs coins aux (Wire.compileWire g) +
      ((Nat.cast (2^918 : Nat) : R)⁻¹ + setupLoss R (2*r)) := by
  let p := Wire.compileWire g
  have change := avgLe coins.xs fun x => avgLe pads.xs fun z => transfer (build (aux x) z p)
  simp only [avgAdd,avgConst _ posPads,avgConst _ pos] at change
  have cmp := averaged (backgrounds coins).xs (environment aux p)
    (prodPos _ _ pos (prodPos _ _ posPads posContext)) hq ht
  have step := OrderedAdd.add_le_add cmp (Preorder.le_refl (setupLoss R (2*r)))
  unfold backgrounds at step
  simp only [productMean,environment] at step
  have h := Preorder.le_trans change step
  rw [Semiring.add_assoc _ _ (setupLoss R (2*r))] at h
  have first := avgLe coins.xs fun x => finiteLe (aux x) p
  simp only [rawEq] at first
  simp only [wireSuccess,Wire.successEq,targetScore,decisionGap,digestPairs,
    backgrounds,productMean,environment,pairSuccess]
  exact Preorder.le_trans first h

theorem comparison (pos : 0 < coins.xs.length) (hr : r ≤ 2^59) (ht : t ≤ 2^104) :
    wireSuccess coins aux g ≤ targetScore coins aux g + decisionGap coins aux g +
      digestPairs coins aux (Wire.compileWire g) + (Nat.cast (2^133 : Nat) : R)⁻¹ :=
  Preorder.le_trans (raw coins aux g pos (by omega) ht)
    (OrderedAdd.add_le_add (Preorder.le_refl _)
      (costLimit (bits := 785) (cap := 2^60) (by omega) (by decide +kernel) (by decide +kernel)))

#print axioms structuredMean
#print axioms uniformMean
#print axioms averaged
#print axioms raw
#print axioms comparison
end
end LatticePost.QuantumTarget
