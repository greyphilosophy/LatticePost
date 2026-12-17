import QuantumProgramming

/-!
Uniform means of finite experiments. The only division assumed is
by positive natural counts, stated explicitly for the scalar type.
-/
namespace LatticePost.Adaptive
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform
noncomputable section
attribute [local instance] Semiring.natCast
variable {R I X Y : Type} {n k : Nat} [CommRing R] [LinearOrder R] [OrderedRing R]

/-- Scalar instance required to interpret probabilities. -/
class Fractions (R : Type) [CommRing R] [LinearOrder R] [OrderedRing R] where
  inv : Nat → R
  pos : ∀ n, 0 ≤ inv n
  cancel : ∀ n, 0 < n → inv n * Nat.cast n = 1

variable [Fractions R]

def avg (ds : List X) (f : X → R) := Fractions.inv ds.length * sum ds f

theorem avgLe (ds : List X) {f g : X → R} (h : ∀ x, f x ≤ g x) :
    avg ds f ≤ avg ds g :=
  OrderedRing.mul_le_mul_of_nonneg_left (sumLe ds h) (Fractions.pos _)

theorem avgConst (ds : List X) (h : 0 < ds.length) (z : R) :
    avg ds (fun _ => z) = z := by
  rw [avg,copies,← Semiring.mul_assoc,Fractions.cancel _ h,Semiring.one_mul]

theorem avgZero (ds : List X) : avg ds (fun _ => (0:R)) = 0 := by
  rw [avg,sumZero,Semiring.mul_zero]

theorem avgAdd (ds : List X) (f g : X → R) :
    avg ds (fun x => f x + g x) = avg ds f + avg ds g := by
  unfold avg
  rw [sumAdd,Semiring.left_distrib]

theorem avgMul (ds : List X) (c : R) (f : X → R) :
    avg ds (fun x => c * f x) = c * avg ds f := by
  unfold avg
  rw [scalar]
  grind

omit [LinearOrder R] [OrderedRing R] [Fractions R] in
theorem sumSub (ds : List X) (f g : X → R) :
    sum ds (fun x => f x - g x) = sum ds f - sum ds g := by
  have eq (x y : R) : x - y = x + -y := by grind
  simp only [eq,sumAdd,negSum]

theorem avgSub (ds : List X) (f g : X → R) :
    avg ds (fun x => f x - g x) = avg ds f - avg ds g := by
  unfold avg
  rw [sumSub]
  grind

theorem avgSum (ds : List X) (ys : List Y) (f : X → Y → R) :
    avg ds (fun d => sum ys (f d)) = sum ys (fun y => avg ds (fun d => f d y)) := by
  unfold avg
  rw [exchange,scalar]

theorem avgSwap (ds : List X) (ys : List Y) (f : X → Y → R) :
    avg ds (fun d => avg ys (f d)) = avg ys (fun y => avg ds (fun d => f d y)) := by
  unfold avg
  rw [scalar,scalar,exchange]
  grind

omit [LinearOrder R] [OrderedRing R] [Fractions R] in
theorem sumAppendR (xs ys : List X) (f : X → R) :
    sum (xs ++ ys) f = sum xs f + sum ys f := by
  unfold sum
  induction xs with
  | nil => simp only [List.nil_append,List.map_nil,List.foldr_nil]; grind
  | cons x xs ih => simp only [List.cons_append,List.map_cons,List.foldr_cons,ih]; grind

omit [LinearOrder R] [OrderedRing R] [Fractions R] in
theorem productSum (xs : Space X n) (ys : Space Y k) (f : X × Y → R) :
    sum (product xs ys).xs f = sum xs.xs (fun x => sum ys.xs (fun y => f (x,y))) := by
  suffices ∀ ds : List X, sum (ds.flatMap fun x => ys.xs.map fun y => (x,y)) f =
      sum ds (fun x => sum ys.xs (fun y => f (x,y))) from this _
  intro ds
  induction ds with
  | nil => rfl
  | cons x ds ih =>
    rw [List.flatMap_cons,sumAppendR,ih]
    simp only [sum,List.map_cons,List.map_map,List.foldr_cons]
    rfl

/-- A bijection on pairs leaves the iterated uniform means unchanged. -/
theorem rearrange (xs : Space X n) (ys : Space Y k) (f : X × Y → R)
    (change undo : X × Y → X × Y)
    (left : ∀ p, undo (change p) = p) (right : ∀ p, change (undo p) = p) :
    avg xs.xs (fun x => avg ys.xs (fun y => f (change (x,y)))) =
    avg xs.xs (fun x => avg ys.xs (fun y => f (x,y))) := by
  let d := product xs ys
  have h := permSum (permute change undo left right d.xs d.once d.all) f
  have h' : sum (product xs ys).xs (fun p => f (change p)) = sum (product xs ys).xs f := by
    simp only [sum,List.map_map] at h
    exact h
  rw [productSum,productSum] at h'
  unfold avg
  rw [scalar,scalar,h']

omit [Fractions R] in
theorem sumPos (xs : List X) (f : X → R) (h : ∀ x, 0 ≤ f x) :
    0 ≤ sum xs f := by
  rw [← sumZero (R := R) xs]
  exact sumLe xs h

theorem seedCount : 0 < seeds.xs.length := by
  rw [seeds.size]
  exact Nat.pow_pos (by decide)

set_option exponentiation.threshold 8000 in
theorem setupCount : 0 < setups.xs.length := by
  rw [setups.size]
  exact Nat.pow_pos (by decide)

theorem oracleCount : 0 < tables.xs.length := by rw [tables.size]; exact tablePositive

#print axioms rearrange
end
end LatticePost.Adaptive
