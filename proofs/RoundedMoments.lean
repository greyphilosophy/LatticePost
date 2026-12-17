import Rounded128

/-! Independent restarts, conditional on the same key, base challenge
    oracle and auxiliary tables. No post-measurement state is reused. -/
namespace LatticePost.RoundedBridge
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open FullColumn

private theorem positive (j : Submission → Option Check) (h : Oracle)
    (c : Client b R Submission) (u : I → R) :
    0 ≤ eval j h c u ∧ 0 ≤ decline j h c u := by
  induction c generalizing u with
  | abort => exact ⟨Preorder.le_refl _,positiveEnergy b u⟩
  | send o =>
    rw [QuantumForgery.eval,decline]
    cases j o with
    | none => exact ⟨Preorder.le_refl _,positiveEnergy b u⟩
    | some a =>
      simp only [value,winValue]
      split <;> exact (by constructor <;> first | exact positiveEnergy b u | exact Preorder.le_refl _)
  | read _ _ ih => exact ih _
  | see bs lab next ih =>
    rw [QuantumForgery.eval,decline]
    constructor
    · rw [← sumZero (R := R) bs.xs]
      exact sumLe bs.xs (fun i => (ih i (part lab i u)).1)
    · rw [← sumZero (R := R) bs.xs]
      exact sumLe bs.xs (fun i => (ih i (part lab i u)).2)
  | sample next ih =>
    rw [QuantumForgery.eval,decline]
    exact ⟨meanPos _ fun z => meanPos _ fun v => (ih z v u).1,
      meanPos _ fun z => meanPos _ fun v => (ih z v u).2⟩

variable (aux : X → Aux) (p : Player b R X) (z : Settings X) (h : Oracle) (a : Matrix)

def x (col : Relation) :=
  eval (check aux z a (Ordinary.compress col)) h (p.tree z a col) (p.start z a col)

def y (pub : Ordinary.Public) :=
  avg Ordinary.coins.xs fun v => x aux p z h a (Ordinary.liftKey pub v)

theorem xRange (col : Relation) : 0 ≤ x aux p z h a col ∧ x aux p z h a col ≤ 1 := by
  have comp := QuantumForgery.complement (check aux z a (Ordinary.compress col)) h
    (p.tree z a col) (p.start z a col)
  rw [p.norm] at comp
  have pos := positive (check aux z a (Ordinary.compress col)) h (p.tree z a col) (p.start z a col)
  unfold x
  grind

theorem yRange (pub : Ordinary.Public) : 0 ≤ y aux p z h a pub ∧ y aux p z h a pub ≤ 1 := by
  have le := avgLe Ordinary.coins.xs (fun v =>
    (xRange aux p z h a (Ordinary.liftKey pub v)).2)
  rw [avgConst _ coinCount] at le
  exact ⟨meanPos _ (fun _ => (xRange aux p z h a _).1),le⟩

theorem cap (q : R) : 256 * ((1-q)^3 * q) ≤ 27 := by
  have a : 0 ≤ (4*q-1)^2 := OrderedRing.sq_nonneg
  have b : 0 ≤ (4*q-5)^2 := OrderedRing.sq_nonneg
  have h := OrderedRing.mul_nonneg a (show 0 ≤ (4*q-5)^2 + 2 from by grind)
  grind

theorem splitBound (u v : R) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    u ≤ (1-v)^3 * u + 3*v := by
  have a := OrderedRing.mul_nonneg (show 0 ≤ 1-u by grind) hv.1
  have b := OrderedRing.mul_nonneg hu.1 (show 0 ≤ v^2 from OrderedRing.sq_nonneg)
  have c := OrderedRing.mul_nonneg b (show 0 ≤ 3-v by grind)
  grind

def filtered (col : Relation) :=
  (1 - y aux p z h a (Ordinary.compress col))^3 * x aux p z h a col

theorem noise : 256 * avg Ordinary.columns.xs (filtered aux p z h a) ≤ 27 := by
  rw [← weightedLift,← avgMul]
  have bound (col : Relation) : 256 * (avg Ordinary.coins.xs fun v =>
        filtered aux p z h a (Ordinary.liftKey (Ordinary.compress col) v)) ≤ 27 := by
    simp only [filtered,Ordinary.roundTrip,avgMul]
    exact cap (y aux p z h a (Ordinary.compress col))
  have step := avgLe Ordinary.columns.xs bound
  rw [avgConst _ columnCount] at step
  exact step

#print axioms xRange
#print axioms yRange
#print axioms cap
#print axioms splitBound
#print axioms noise
end
end LatticePost.RoundedBridge
