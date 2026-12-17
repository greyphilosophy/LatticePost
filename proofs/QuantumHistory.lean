import QuantumSwitch

/-! Average an entire history over the original uniform table and a fresh seed. -/
namespace LatticePost.Adaptive
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform
noncomputable section
attribute [local instance] Semiring.natCast
variable {R I X Y : Type} {n k : Nat} [CommRing R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n} {N c t : Nat}

variable [Fractions R]

def scoreQ (act : Wide.Action) (p : PlayQ b R) (U : History I R) :=
  avg tables.xs fun h => play act p h (U h)

def charge (b : Space I n) (N c : Nat) (s : R) (p : Nat) (U : History I R) :=
  avg tables.xs fun h => avg seeds.xs (fee b N c s p U h)

def stage (r : Scheme) (m : Wide.Msg) (next : Option Signature → PlayQ b R)
    (U : History I R) (act : Wide.Action) (d : Wide.Bundle) :=
  avg tables.xs fun h =>
    play act (next (r.check m d (h (r.point m d)))) h (U h)

def prior (r : Scheme) (m : Wide.Msg) (next : Option Signature → PlayQ b R)
    (U : History I R) (act : Wide.Action) :=
  avg Wide.bundles.xs (stage r m next U act)

theorem priorReal (r : Scheme) (m : Wide.Msg) (next : Option Signature → PlayQ b R)
    (U : History I R) :
    scoreQ (real r) (.sign m next) U = prior r m next U (real r) := by
  simp only [scoreQ,play,real,avgConst _ seedCount]
  rw [avgSwap]
  rfl

theorem swapMean (r : Scheme) (m : Wide.Msg) (next : Option Signature → PlayQ b R)
    (U : History I R) (s : R) (d : Wide.Bundle) :
    avg tables.xs (fun h => avg seeds.xs (fun z => loss r m next U s h z d)) =
    s * (stage r m next U (fresh r) d -
      avg tables.xs (fun h => avg seeds.xs (newTrial r m next U d h))) := by
  let x := r.point m d
  let f := fun p : Oracle × Seeds => newTrial r m next U d p.1 p.2
  have eq : avg tables.xs (fun h => avg seeds.xs (fun z =>
      newTrial r m next U d (replace h z x) (h x))) =
      avg tables.xs (fun h => avg seeds.xs (newTrial r m next U d h)) :=
    rearrange tables seeds f (switch x) (switch x) (twice x) (twice x)
  simp only [loss,avgMul,avgSub,avgConst _ seedCount]
  rw [eq]
  rfl

theorem switchMean (r : Scheme) (p : Nat) (m : Wide.Msg) (atom : Atom Wide.bundles.xs (r.point m) p)
    (next : Option Signature → PlayQ b R) (fit : FitsQ N (c+1) t (next none))
    (hc : 0 < c) (le : c < N) (U : History I R) (s : R) (hs : 0 ≤ s) :
    s * (prior r m next U (fresh r) - scoreQ (fresh r) (.sign m next) U) ≤
      charge b N c s p U := by
  have h := avgLe tables.xs (fun h => avgLe seeds.xs
    (trialBound r m p atom next fit hc le U s hs h))
  have eq : avg tables.xs (fun h => avg seeds.xs (fun z =>
      avg Wide.bundles.xs (loss r m next U s h z))) =
      avg Wide.bundles.xs (fun d => avg tables.xs (fun h => avg seeds.xs
        (fun z => loss r m next U s h z d))) := by
    rw [avgSwap Wide.bundles.xs tables.xs]
    apply congrArg (avg tables.xs)
    funext h
    exact avgSwap seeds.xs Wide.bundles.xs (loss r m next U s h)
  rw [eq] at h
  simp only [swapMean,avgMul,avgSub] at h
  rw [avgSwap Wide.bundles.xs tables.xs] at h
  exact h

def observed (i : Input) (U : History I R) (j : Seeds) : History I R :=
  fun h => select (h i) j (U h)

theorem priorBranches (r : Scheme) (m : Wide.Msg) (next : Option Signature → PlayQ b R)
    (U : History I R) (act : Wide.Action) (d : Wide.Bundle) :
    stage r m next U act d =
      sum seeds.xs (fun j => scoreQ act (next (r.check m d j)) (observed (r.point m d) U j)) := by
  unfold stage scoreQ
  rw [← avgSum]
  apply congrArg (avg tables.xs)
  funext h
  exact (branchScore act (fun j => next (r.check m d j)) (h (r.point m d)) h (U h)).symm

theorem factorPos (s : R) (p : Nat) : 0 ≤ rate p * (2 * s^2) :=
  OrderedRing.mul_nonneg (ratePos _) (OrderedRing.mul_nonneg (by grind) OrderedRing.sq_nonneg)

theorem chargePos (hc : 0 < c) (le : c ≤ N) (U : History I R) (s : R) (p : Nat) :
    0 ≤ charge b N c s p U := by
  unfold charge
  rw [← avgZero (R := R) tables.xs]
  apply avgLe
  intro h
  rw [← avgZero (R := R) seeds.xs]
  apply avgLe
  intro z
  have a := positiveEnergy b (U h)
  have w := OrderedRing.mul_nonneg (factorPos s p)
    (budgetNonneg b hc le (U h) (fun x => U (replace h z x)))
  unfold fee
  grind

theorem observedCharge (hc : 0 < c) (N : Nat) (s : R) (p : Nat) (i : Input)
    (U : History I R) :
    sum seeds.xs (fun j => charge b N (c+1) s p (observed i U j)) ≤ charge b N c s p U := by
  unfold charge
  rw [← avgSum]
  apply avgLe
  intro h
  rw [← avgSum]
  apply avgLe
  intro z
  simp only [fee,observed,sumAdd,scalar,selectEnergy]
  exact OrderedAdd.add_le_add (Preorder.le_refl _)
    (OrderedRing.mul_le_mul_of_nonneg_left
      (selectBudget b N c hc h _ (localWrite h z) (U h) (fun x => U (replace h z x)) i)
      (factorPos s p))

theorem seenCharge (N c : Nat) (s : R) (p : Nat) (U : History I R)
    (xs : Space X k) (lab : I → X) :
    sum xs.xs (fun j => charge b N c s p (fun h => part lab j (U h))) = charge b N c s p U := by
  unfold charge
  rw [← avgSum]
  apply congrArg (avg tables.xs)
  funext h
  rw [← avgSum]
  apply congrArg (avg seeds.xs)
  funext z
  unfold fee
  rw [sumAdd,scalar,splitBudget]
  unfold part
  rw [partition]

theorem readCharge (hc : 0 < c) (N : Nat) (s : R) (p : Nat) (U : History I R) (r : Reader b R) :
    charge b N (c+1) s p (fun h => (gate r h).act (U h)) ≤ charge b N c s p U := by
  apply avgLe
  intro h
  apply avgLe
  intro z
  unfold fee
  rw [Gate.preserve]
  exact OrderedAdd.add_le_add (Preorder.le_refl _)
    (OrderedRing.mul_le_mul_of_nonneg_left
      (readBudget N c hc r h _ (localWrite h z) (U h) (fun x => U (replace h z x)))
      (factorPos s p))

#print axioms swapMean
#print axioms switchMean
#print axioms priorBranches
#print axioms observedCharge
end
end LatticePost.Adaptive
