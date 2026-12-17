import HiddenQuery

/-!
Weighted form for an unobserved, possibly rejected, programming point.
Weights may depend on the changed address but the continuation starts
in the same state and has the same final event for every address.
-/
namespace LatticePost.Hidden
open Lean.Grind
attribute [local instance] Semiring.natCast
variable {R V X : Type} [CommRing R] [LinearOrder R] [OrderedRing R]
variable {g : Geometry R V} {xs : List X}

def keep (f : X → Bool) (s : Slot g xs) : Slot g xs :=
  { s with
    change := fun x => if f x then s.change x else s.base
    support := by
      intro x v w
      split
      · exact s.support x v w
      · grind }

theorem restrictRef (f : X → Bool) (u : V) (ss : List (Slot g xs)) :
    refRun u (ss.map (keep f)) = refRun u ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [List.map_cons,refRun,ih]; rfl

theorem restrictAlt (f : X → Bool) (u : V) (x : X) (ss : List (Slot g xs)) :
    altRun u x (ss.map (keep f)) = if f x then altRun u x ss else refRun u ss := by
  induction ss with
  | nil => simp [altRun,refRun]
  | cons s ss ih =>
    rw [List.map_cons,altRun,ih]
    cases h : f x <;> simp [keep,h,altRun,refRun]

private theorem weightedSum (xs : List X) (w a b : X → R) (p : R)
    (h : ∀ x, w x * a x ≤ p * b x) :
    sum xs (fun x => w x * a x) ≤ p * sum xs b := by
  induction xs with
  | nil => simp only [sum,List.map_nil,List.foldr_nil]; grind
  | cons x xs ih =>
    have head := h x
    change w x * a x + sum xs (fun x => w x * a x) ≤ p * (b x + sum xs b)
    rw [Semiring.left_distrib]
    grind

/-- A subprobability weight is enough. In particular, never divide by
    the rejection probability when a private draw is discarded. -/
theorem weighted (u : V) (ok : energy g u ≤ 1) (ss : List (Slot g xs)) (event : Op g)
    (w : X → R) (p : R) (pos : 0 ≤ p) (bounds : ∀ x, 0 ≤ w x ∧ w x ≤ p) :
    sum xs (fun x => w x *
      (probability event (refRun u ss) - probability event (altRun u x ss))) ≤
      p * (4 * (Nat.cast ss.length : R)^2) := by
  classical
  let a := fun x => probability event (refRun u ss) - probability event (altRun u x ss)
  let f := fun x => decide (0 ≤ a x)
  have h := hiddenPrefix u ok (ss.map (keep f)) event
  rw [List.length_map,restrictRef] at h
  refine Preorder.le_trans ?_ (OrderedRing.mul_le_mul_of_nonneg_left h pos)
  apply weightedSum xs w a
  intro x
  rw [restrictAlt]
  by_cases e : 0 ≤ a x
  · rw [if_pos (show f x = true from decide_eq_true e)]
    exact OrderedRing.mul_le_mul_of_nonneg_right (bounds x).2 e
  · rw [if_neg (show ¬ f x = true by simp [f,e])]
    have neg : a x ≤ 0 := (LinearOrder.le_total _ _).resolve_left e
    have upper := OrderedRing.mul_le_mul_of_nonneg_left neg (bounds x).1
    grind

#print axioms weighted
end LatticePost.Hidden
