import Variance
import ActionLaw

/-! Eliminate one independent input coordinate and account for the
    contribution to variance before and after averaging that coordinate. -/
namespace LatticePost.Completion.Variance
open Fork.Ideal PointMass
open scoped Lean.Grind
variable {I : Type} {N b k : Nat}
set_option maxHeartbeats 1000000

theorem sparseSpread {A : Type} (xs : List A) (is : List I) (f : I → A → Int)
    (p : I → Bool) (size : (is.filter p).length ≤ k)
    (fixed : ∀ i, p i = false → ∀ x y, f i x = f i y) :
    spread xs (fun x => sumZ is (fun i => f i x)) ≤ k*sumZ is (fun i => spread xs (f i)) := by
  have h := leZ xs (fun x => leZ xs (fun y => sparse is (fun i => f i x-f i y) p size
      (fun i off => by dsimp only; rw [fixed i off x y,Int.sub_self])))
  simp only [subZ,double,mulZ] at h
  have swap (g : A → I → Int) :
      sumZ xs (fun x => sumZ is (fun i => g x i)) =
        sumZ is (fun i => sumZ xs (fun x => g x i)) := commuteZ _ _ _
  simp only [swap] at h
  have e (i : I) : sumZ xs (fun x => sumZ xs (fun y => (f i x-f i y)*(f i x-f i y))) =
      2*spread xs (f i) := double _ _
  simp only [e,mulZ] at h
  rw [Int.mul_left_comm (k : Int) 2] at h
  omega

abbrev Table (N b : Nat) := Tuple N b
abbrev points (N b : Nat) := (tuples N b).xs
abbrev letters (b : Nat) := (digits b).xs

def row (f : Table N b → Int) (j : Fin N) (x : Table N b) (v : Fin b) :=
  f (replace x j v)

def avg (j : Fin N) (f : Table N b → Int) (x : Table N b) :=
  sumZ (letters b) (row f j x)

theorem mean (j : Fin N) (f : Table N b → Int) :
    sumZ (points N b) (avg j f) = b * sumZ (points N b) f := by
  have h (g : Table N b → Nat) :
      sumZ (points N b) (fun x => ((total (letters b) (fun v => g (replace x j v))) : Int)) =
        b*(total (points N b) g : Int) := by
    rw [castZ,← fresh,Int.natCast_mul]
  have each (x : Table N b) : avg j f x =
      ↑(total (letters b) (fun v => (f (replace x j v)).toNat)) -
      (total (letters b) (fun v => (-f (replace x j v)).toNat) : Int) := rfl
  rw [funext each,subZ,h (fun x => (f x).toNat),h (fun x => (-f x).toNat)]
  rw [sumZ,Int.mul_sub]

theorem split (j : Fin N) (f : Table N b → Int) :
    (b:Int)*b*spread (points N b) f =
      spread (points N b) (avg j f) + (points N b).length *
      sumZ (points N b) (fun x => spread (letters b) (row f j x)) := by
  have sq (x : Table N b) : spread (letters b) (row f j x) =
      b*avg j (fun y => f y*f y) x - avg j f x*avg j f x := by
    rw [spread,show (letters b).length = b from (digits b).size]; rfl
  simp only [sq,subZ,mulZ,mean]
  rw [spread,spread,mean]
  grind -cutsat

#print axioms sparseSpread
#print axioms mean
#print axioms split
end LatticePost.Completion.Variance
