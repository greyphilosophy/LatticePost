import HintNoise

/-! Total variance for a finite product with conditionally centered
    noise. The square of the population size clears all denominators. -/
namespace LatticePost.Completion.Variance
open Fork.Ideal PointMass
open ClassicalGame (prodSum)
open scoped Lean.Grind
variable {A B : Type} {n m : Nat}
set_option maxHeartbeats 1300000

theorem prodZ (xs : Space A n) (ys : Space B m) (f : A × B → Int) :
    sumZ (product xs ys).xs f =
      sumZ xs.xs (fun x => sumZ ys.xs (fun y => f (x,y))) := by
  have eq (x : A) : sumZ ys.xs (fun y => f (x,y)) =
      ↑(total ys.xs (fun y => (f (x,y)).toNat)) -
      (total ys.xs (fun y => (-f (x,y)).toNat) : Int) := rfl
  simp only [eq,subZ,castZ]
  rw [sumZ,prodSum,prodSum]

variable (xs : Space A n) (ys : Space B m) (f : A → Int) (g : A → B → Int)

def joint (p : A × B) := f p.1 + g p.1 p.2

theorem jointMean (zero : ∀ x, sumZ ys.xs (g x) = 0) :
    sumZ (product xs ys).xs (joint f g) = m*sumZ xs.xs f := by
  rw [prodZ]
  simp only [joint,addZ,constZ,zero,Int.add_zero,ys.size,mulZ]

theorem jointSecond (zero : ∀ x, sumZ ys.xs (g x) = 0) :
    sumZ (product xs ys).xs (fun p => joint f g p * joint f g p) =
      m*sumZ xs.xs (fun x => f x*f x) +
      sumZ xs.xs (fun x => sumZ ys.xs (fun y => g x y*g x y)) := by
  have eq (u v : Int) : (u+v)*(u+v) = (u*u + (2*u)*v)+v*v := by grind -cutsat
  rw [prodZ]
  simp only [joint,eq,addZ,constZ,mulZ,zero,Int.mul_zero,Int.add_zero,ys.size]

theorem jointSpread (zero : ∀ x, sumZ ys.xs (g x) = 0) :
    spread (product xs ys).xs (joint f g) =
    (m:Int)*m*spread xs.xs f + (n:Int)*m*
      sumZ xs.xs (fun x => sumZ ys.xs (fun y => g x y*g x y)) := by
  rw [spread,jointMean xs ys f g zero,jointSecond xs ys f g zero,spread,
      (product xs ys).size,xs.size,Int.natCast_mul]
  grind -cutsat

theorem jointBound (l M V : Nat) (zero : ∀ x, sumZ ys.xs (g x) = 0)
    (energy : ∀ x, sumZ ys.xs (fun y => g x y*g x y) ≤ m*((l:Int)*f x))
    (meanCap : sumZ xs.xs f ≤ n*(M:Int))
    (variance : spread xs.xs f ≤ (n:Int)*n*V) :
    sumZ (product xs ys).xs (joint f g) ≤ (n*m : Nat)*(M:Int) ∧
    spread (product xs ys).xs (joint f g) ≤
      ((n*m : Nat):Int)*(n*m : Nat)*(V+(l:Int)*M) := by
  have en := leZ xs.xs energy
  rw [mulZ,mulZ] at en
  have nn := Int.natCast_nonneg n
  have mm := Int.natCast_nonneg m
  constructor
  · rw [jointMean xs ys f g zero,Int.natCast_mul]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left meanCap mm) (Int.le_of_eq (by ac_rfl))
  · rw [jointSpread xs ys f g zero,Int.natCast_mul]
    have en' := Int.le_trans en (Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul_of_nonneg_left meanCap (Int.natCast_nonneg _)) mm)
    refine Int.le_trans (Int.add_le_add
      (Int.mul_le_mul_of_nonneg_left variance (Int.mul_nonneg mm mm))
      (Int.mul_le_mul_of_nonneg_left en' (Int.mul_nonneg nn mm))) (Int.le_of_eq ?_)
    grind -cutsat

#print axioms jointSpread
#print axioms jointBound
end LatticePost.Completion.Variance
