import FiberMoment

/-! Integer-valued variance. The population is a list, with repetitions.
    spread is variance multiplied by the square of the population size. -/
namespace LatticePost.Completion.Variance
open Fork.Ideal
open scoped Lean.Grind
variable {A I : Type}

def spread (xs : List A) (f : A → Int) :=
  xs.length * sumZ xs (fun x => f x * f x) - sumZ xs f * sumZ xs f

theorem mulRight (xs : List A) (f : A → Int) (v : Int) :
    sumZ xs (fun x => f x * v) = sumZ xs f * v := by
  simp only [Int.mul_comm _ v,mulZ]

theorem nonneg (xs : List A) {f : A → Int} (h : ∀ x, 0 ≤ f x) :
    0 ≤ sumZ xs f := by
  have p := leZ xs (f := fun _ => 0) h
  rwa [constZ,Int.mul_zero] at p

theorem double (xs : List A) (f : A → Int) :
    sumZ xs (fun x => sumZ xs (fun y => (f x-f y)*(f x-f y))) =
      2*spread xs f := by
  have expand (x y : Int) : (x-y)*(x-y) = x*x + y*y - 2*(x*y) := by grind -cutsat
  simp only [expand,subZ,addZ,constZ,mulZ,mulRight,spread]
  grind -cutsat

theorem squarePos (x : Int) : 0 ≤ x*x := by
  rw [← Int.natAbs_mul_self]
  exact Int.natCast_nonneg _

theorem positive (xs : List A) (f : A → Int) : 0 ≤ spread xs f := by
  have h := nonneg xs (fun x => nonneg xs (fun y => squarePos (f x-f y)))
  rw [double] at h
  omega

theorem constant (xs : List A) (v : Int) : spread xs (fun _ => v) = 0 := by
  rw [spread,constZ,constZ]
  grind -cutsat

theorem cauchy (xs : List I) (f : I → Int) :
    sumZ xs f * sumZ xs f ≤ xs.length * sumZ xs (fun i => f i*f i) :=
  Int.sub_nonneg.mp (positive xs f)

theorem filtered (xs : List I) (p : I → Bool) (f : I → Int)
    (zero : ∀ i, p i = false → f i = 0) :
    sumZ (xs.filter p) f = sumZ xs f := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    cases h : p i with
    | false => simp [List.filter,h,consZ,zero i h,ih]
    | true => simp [List.filter,h,consZ,ih]

theorem sparse (xs : List I) (f : I → Int) (p : I → Bool)
    {k : Nat} (size : (xs.filter p).length ≤ k)
    (zero : ∀ i, p i = false → f i = 0) :
    sumZ xs f * sumZ xs f ≤ k * sumZ xs (fun i => f i*f i) := by
  have h := cauchy (xs.filter p) f
  rw [filtered _ _ _ zero,filtered _ _ _ (fun i e => by rw [zero i e,Int.mul_zero])] at h
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr size)
    (nonneg _ (fun i => squarePos (f i))))

#print axioms double
#print axioms sparse
end LatticePost.Completion.Variance
