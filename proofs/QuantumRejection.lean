import QuantumOracle
import WideSimulation

/-!
Second change in docs/quantum-comparison.md, §3. Work with counts and
unnormalized sums. Each continuation may depend on the setup, classical
prefix and fresh seed, but has no extra input from the hidden draw.
-/
namespace LatticePost.Hidden
open Lean.Grind PointMass Classical
noncomputable section
set_option exponentiation.threshold 8000
attribute [local instance] Semiring.natCast
variable {R X D I : Type} {n m : Nat} [CommRing R] [LinearOrder R] [OrderedRing R]

theorem natPos (k : Nat) : 0 ≤ (Nat.cast k : R) := by
  induction k with
  | zero => rw [Semiring.natCast_zero]; exact Preorder.le_refl _
  | succ k ih => rw [Semiring.natCast_succ]; have : (0 : R) ≤ 1 := OrderedRing.zero_le_one; grind

theorem natLe {k l : Nat} (h : k ≤ l) : (Nat.cast k : R) ≤ Nat.cast l := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Semiring.natCast_add]
  have := natPos (R := R) d
  grind

def massAtReject (ds : List D) (pt : D → X) (rej : D → Prop) (x : X) :=
  total ds fun d => bit (rej d ∧ pt d = x)

omit [LinearOrder R] [OrderedRing R] in
theorem regroup (xs : Space X n) (ds : List D) (pt : D → X) (rej : D → Prop)
    (f : X → R) :
    sum ds (fun d => if rej d then f (pt d) else 0) =
      sum xs.xs (fun x => Nat.cast (massAtReject ds pt rej x) * f x) := by
  unfold massAtReject
  induction ds with
  | nil =>
    simp only [total,Semiring.natCast_zero,Semiring.zero_mul,sumZero]
    rfl
  | cons d ds ih =>
    change (if rej d then f (pt d) else 0) + sum ds _ = _
    simp only [total,Semiring.natCast_add,Semiring.right_distrib,sumAdd,ih]
    apply congrArg (· + _)
    refine Eq.trans (oneAddress xs (pt d) (if rej d then f (pt d) else 0)).symm ?_
    apply congrArg (sum xs.xs)
    funext x
    by_cases r : rej d <;> by_cases e : pt d = x <;>
      simp only [r,e,bit,if_true,if_false,and_self,false_and,true_and,
        Semiring.natCast_zero,Semiring.natCast_one,Semiring.zero_mul,Semiring.one_mul]

open ClassicalGame Transform

def addresses := product (tuples 64 256) (tuples 1536 16)

structure Trial (b : Space I m) (R : Type) [CommRing R] [LinearOrder R] [OrderedRing R] where
  sk : Secrets
  expand : Expand
  msg : Wide.Msg
  freshSeed : Seeds
  start : I → R
  norm : energy (coords b) start ≤ 1
  calls : List (Query b R Input)
  outcome : I → Prop

variable {b : Space I m}

def rejects (a : Matrix) (t : Trial b R) (d : Wide.Bundle) :=
  (Wide.honest a t.sk t.expand).check t.msg d t.freshSeed = none

def gapAt (a : Matrix) (t : Trial b R) :=
  sum Wide.bundles.xs fun d =>
    if rejects a t d then bias addresses t.start t.calls t.outcome (Wide.point a t.msg d)
    else 0

theorem rejected (a : Matrix) (t : Trial b R) :
    let cost := (Nat.cast (Wide.peak a) : R) * (4 * (Nat.cast t.calls.length : R)^2)
    gapAt a t ≤ cost ∧ -gapAt a t ≤ cost := by
  unfold gapAt
  rw [regroup addresses]
  apply twoSided addresses t.start t.calls t.norm t.outcome _ _ (natPos _)
  intro x
  refine ⟨natPos _,natLe (Nat.le_trans ?_ (Wide.atoms a t.msg x))⟩
  unfold massAtReject
  apply monotone
  intro d
  unfold bit
  split <;> split <;> grind

omit [LinearOrder R] [OrderedRing R] in
private theorem countScale (ds : List D) (f : D → Nat) (v : R) :
    sum ds (fun d => Nat.cast (f d) * v) = Nat.cast (total ds f) * v := by
  induction ds with
  | nil => simp only [total,Semiring.natCast_zero,Semiring.zero_mul]; rfl
  | cons d ds ih =>
    change Nat.cast (f d) * v + sum ds _ = _
    rw [ih,total,Semiring.natCast_add,Semiring.right_distrib]


private theorem averaged (ds : List D) (w : D → Nat) (s count : Nat)
    (avgNat : total ds w * s < count) (f : D → R) (v : R) (hv : 0 ≤ v)
    (h : ∀ a, f a ≤ Nat.cast (w a) * v) :
    sum ds f * Nat.cast s ≤ Nat.cast count * v := by
  have le := sumLe ds h
  rw [countScale] at le
  refine Preorder.le_trans (OrderedRing.mul_le_mul_of_nonneg_right le (natPos _)) ?_
  have avg := natLe (R := R) (Nat.le_of_lt avgNat)
  rw [Semiring.natCast_mul] at avg
  have order (x y z : R) : x * y * z = x * z * y := by grind
  rw [order]
  exact OrderedRing.mul_le_mul_of_nonneg_right avg hv

/-- Divide both inequalities by the number of matrices and bundles and
    by 2^2301. The inputs may be chosen separately for each matrix. -/
theorem rejectedAverage (t : Matrix → Trial b R) (J : Nat)
    (schedule : ∀ a, (t a).calls.length = J) :
    let delta := sum setups.xs fun a => gapAt a (t a)
    let cost := Nat.cast (setups.xs.length * Wide.bundles.xs.length) * (4 * (Nat.cast J : R)^2)
    delta * Nat.cast (2^2301 : Nat) ≤ cost ∧ -delta * Nat.cast (2^2301 : Nat) ≤ cost := by
  have pos : 0 ≤ 4 * (Nat.cast J : R)^2 :=
    OrderedRing.mul_nonneg (by grind) OrderedRing.sq_nonneg
  dsimp only
  constructor
  · refine averaged setups.xs Wide.peak _ _ Wide.averagePeak _ _ pos ?_
    intro a
    rw [← schedule a]
    exact (rejected a (t a)).1
  · rw [← negSum]
    refine averaged setups.xs Wide.peak _ _ Wide.averagePeak _ _ pos ?_
    intro a
    rw [← schedule a]
    exact (rejected a (t a)).2

#print axioms regroup
#print axioms rejected
#print axioms rejectedAverage
end
end LatticePost.Hidden
