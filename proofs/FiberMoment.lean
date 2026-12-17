import Selected

/-!
A uniform function into D possible outputs need not have equal fiber
sizes. Bound the fourth central moment of one fiber by exchanging a
single table cell. All expectations are unnormalized finite sums.
-/
namespace LatticePost.Fork
open ClassicalGame PointMass ClassicalStep
open Classical
noncomputable section

open scoped Lean.Grind
namespace Ideal
variable {A B V Y : Type} {n m d : Nat}

/-- Signed sums allow centered quantities. Only final bounds are counts. -/
def sumZ (xs : List A) (f : A → Int) : Int :=
  total xs (fun x => (f x).toNat) - (total xs (fun x => (-f x).toNat) : Int)

theorem consZ (x : A) (xs : List A) (f : A → Int) :
    sumZ (x::xs) f = f x + sumZ xs f := by
  simp only [sumZ,total]
  omega

theorem leZ (xs : List A) {f g : A → Int} (le : ∀ x, f x ≤ g x) :
    sumZ xs f ≤ sumZ xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih => rw [consZ,consZ]; exact Int.add_le_add (le x) ih

theorem castZ (xs : List A) (f : A → Nat) :
    sumZ xs (fun x => (f x : Int)) = (total xs f : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [consZ,ih,total,Int.natCast_add]

theorem addZ (xs : List A) (f g : A → Int) :
    sumZ xs (fun x => f x + g x) = sumZ xs f + sumZ xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [consZ,consZ,consZ,ih]; omega

theorem subZ (xs : List A) (f g : A → Int) :
    sumZ xs (fun x => f x - g x) = sumZ xs f - sumZ xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [consZ,consZ,consZ,ih]; omega

theorem mulZ (xs : List A) (c : Int) (f : A → Int) :
    sumZ xs (fun x => c * f x) = c * sumZ xs f := by
  induction xs with
  | nil => change 0 = c*0; rw [Int.mul_zero]
  | cons x xs ih => rw [consZ,consZ,ih,Int.mul_add]

theorem constZ (xs : List A) (c : Int) :
    sumZ xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => change 0 = 0*c; rw [Int.zero_mul]
  | cons x xs ih =>
    rw [consZ,ih,List.length_cons,Int.natCast_add,Int.natCast_one]
    grind -cutsat

theorem commuteZ (xs : List A) (ys : List B) (f : A → B → Int) :
    sumZ xs (fun x => sumZ ys (f x)) = sumZ ys (fun y => sumZ xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = sumZ ys (fun _ => 0)
    rw [constZ,Int.mul_zero]
  | cons x xs ih => simp only [consZ,addZ,ih]

variable (vs : Space V m) (ys : Space Y d) (fs : Space (Table V Y) n)

include ys

private theorem forceNat (x : V) (y : Y) (test : Table V Y → Nat) :
    total fs.xs (fun f => test (put f x y)) =
      d * total fs.xs (fun f => bit (y = f x) * test f) := by
  let probe := fun p : Table V Y × Y => bit (y = p.1 x) * test p.1
  have e := reindex (product fs ys) (exchange x) (exchange x)
    (exchange_twice x) (exchange_twice x) probe
  rw [prodSum,prodSum] at e
  have eq (f : Table V Y) :
      total ys.xs (fun v => probe (exchange x (f,v))) = test (put f x y) := by
    simpa only [probe,exchange,put,if_true] using single ys y (fun v => test (put f x v))
  simp only [eq] at e
  change _ = total fs.xs (fun f => total ys.xs (fun _ => bit (y = f x) * test f)) at e
  simpa only [constant,ys.size,← scaleL] using e

theorem forceZ (x : V) (y : Y) (test : Table V Y → Int) :
    sumZ fs.xs (fun f => test (put f x y)) =
      (d : Int) * sumZ fs.xs (fun f => (bit (y = f x) : Int) * test f) := by
  have e (f : Table V Y) :
      (bit (y = f x) : Int) * test f =
        (bit (y = f x) * (test f).toNat : Nat) - (bit (y = f x) * (-test f).toNat : Nat) := by
    unfold bit
    split <;> simp <;> omega
  simp only [e,subZ,castZ,Int.mul_sub]
  unfold sumZ
  rw [forceNat ys fs x y (fun f => (test f).toNat),
    forceNat ys fs x y (fun f => (-test f).toNat),Int.natCast_mul,Int.natCast_mul]

omit ys

def countAt (y : Y) (f : Table V Y) := total vs.xs (fun x => bit (y = f x))

def bias (size : Nat) (y : Y) (f : Table V Y) : Int :=
  size * (countAt vs y f : Int) - m

theorem biasChange (size : Nat) (x : V) (y : Y) (f : Table V Y) :
    bias vs size y (put f x y) = bias vs size y f ∨
    bias vs size y (put f x y) = bias vs size y f + size := by
  by_cases e : y = f x
  · left
    have h : put f x y = f := by funext u; unfold put; split <;> grind
    rw [h]
  · right
    have h (u : V) :
        bit (y = put f x y u) = bit (y = f u) + bit (x = u)*1 := by
      by_cases z : x = u
      · subst u; simp [bit,put,e]
      · simp [put,bit,z,Ne.symm z]
    unfold bias countAt
    rw [funext h,plus,single vs x (fun _ => 1),Int.natCast_add,Int.natCast_one]
    grind -cutsat

include ys

/-- Exchanging one cell with a uniform spare output gives an identity
    for centered moments. The sum uses every seed exactly once. -/
theorem centered (y : Y) (k : Int → Int) :
    sumZ fs.xs (fun f => bias vs d y f * k (bias vs d y f)) =
    sumZ fs.xs (fun f => sumZ vs.xs (fun x =>
      k (bias vs d y (put f x y)) - k (bias vs d y f))) := by
  let g := fun f => k (bias vs d y f)
  have atF (f : Table V Y) :
      bias vs d y f * g f =
        sumZ vs.xs (fun x => (d : Int) * ((bit (y = f x) : Int) * g f) - g f) := by
    have e (x : V) : (d : Int) * ((bit (y = f x) : Int) * g f) =
        ((d : Int) * g f) * (bit (y = f x) : Int) := by ac_rfl
    simp only [e,subZ,mulZ,castZ,constZ,vs.size]
    unfold bias countAt
    grind -cutsat
  change sumZ fs.xs (fun f => bias vs d y f * g f) =
    sumZ fs.xs (fun f => sumZ vs.xs (fun x => g (put f x y) - g f))
  simp only [atF]
  rw [commuteZ,commuteZ fs.xs vs.xs]
  apply congrArg (sumZ vs.xs)
  funext x
  rw [subZ,subZ,mulZ,forceZ ys fs x y g]

theorem secondZ (y : Y) :
    sumZ fs.xs (fun f => (bias vs d y f)^2) ≤ (n : Int) * (m * (d : Int)) := by
  have eq := centered vs ys fs y (fun z => z)
  simp only [show ∀ z : Int, z*z = z^2 from fun z => by grind -cutsat] at eq
  rw [eq]
  have le := leZ fs.xs (g := fun _ => sumZ vs.xs (fun _ => (d : Int)))
    (fun f => leZ vs.xs (f := fun x => bias vs d y (put f x y) - bias vs d y f)
      (fun x => by dsimp only; rcases biasChange vs d x y f with e | e <;> omega))
  simpa only [constZ,fs.size,vs.size] using le

omit ys

private theorem squareNonneg (z : Int) : 0 ≤ z^2 := by
  rcases Int.le_total 0 z with h|h
  · have := Int.mul_nonneg h h
    grind -cutsat
  · have := Int.mul_nonneg (show 0 ≤ -z by omega) (show 0 ≤ -z by omega)
    grind -cutsat

/-- Cubic increments cost at most d (5z² + 3d²), including when the
    forced cell already has value y and there is no change. -/
private theorem cubic (z w : Int) (step : w = z ∨ w = z + d) :
    w^3 - z^3 ≤ (d : Int) * (5*z^2 + 3*(d : Int)^2) := by
  have zz := squareNonneg z
  have dd := squareNonneg d
  rcases step with rfl|rfl
  · rw [Int.sub_self]
    exact Int.mul_nonneg (by omega) (by omega)
  · have e : (z+(d : Int))^3-z^3 = (d : Int) * (3*z^2 + 3*z*d + (d : Int)^2) := by
      grind -cutsat
    have sq : 0 ≤ z^2 - 2*z*d + (d : Int)^2 := by
      rw [show z^2 - 2*z*d + (d : Int)^2 = (z-(d:Int))^2 by grind -cutsat]
      exact squareNonneg _
    rw [e]
    apply Int.mul_le_mul_of_nonneg_left _ (by omega)
    rw [show 3*z*d = 3*(z*d) by ac_rfl]
    rw [show 2*z*d = 2*(z*d) by ac_rfl] at sq
    omega

include ys

theorem fourthZ (y : Y) (small : d ≤ m) :
    sumZ fs.xs (fun f => (bias vs d y f)^4) ≤ (n : Int) * (8 * (m:Int)^2 * (d:Int)^2) := by
  have eq := centered vs ys fs y (fun z => z^3)
  have fourth (z : Int) : z*z^3 = z^4 := by grind -cutsat
  simp only [fourth] at eq
  rw [eq]
  have le (f : Table V Y) :
      sumZ vs.xs (fun x => (bias vs d y (put f x y))^3 - (bias vs d y f)^3) ≤
      (m:Int) * ((d:Int) * (5*(bias vs d y f)^2 + 3*(d:Int)^2)) := by
    have e := leZ vs.xs (fun x => cubic _ _ (biasChange vs d x y f))
    simpa only [constZ,vs.size] using e
  apply Int.le_trans (leZ _ le)
  rw [mulZ,mulZ,addZ,mulZ,constZ,fs.size]
  have dm := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr small) (show (0:Int) ≤ d by omega)
  have h : (d:Int)^2 ≤ (m:Int)*d := by
    rw [show (d:Int)^2 = (d:Int)*d by grind -cutsat]
    exact dm
  have s := secondZ vs ys fs y
  have t := Int.mul_le_mul_of_nonneg_left h (show (0:Int) ≤ n by omega)
  have u : (n:Int) * (3*(d:Int)^2) ≤ 3 * (n * (m*(d:Int))) := by
    rw [show (n:Int) * (3*(d:Int)^2) = 3 * (n*(d:Int)^2) by ac_rfl]
    omega
  have endEq : (n:Int) * (8*(m:Int)^2*(d:Int)^2) =
      (m:Int)*(d*(8*(n*(m*(d:Int))))) := by grind -cutsat
  rw [endEq]
  apply Int.mul_le_mul_of_nonneg_left _ (by omega)
  apply Int.mul_le_mul_of_nonneg_left _ (by omega)
  omega

#print axioms centered
#print axioms fourthZ

end Ideal

end
end LatticePost.Fork
