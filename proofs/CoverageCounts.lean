import Moments

/-! A near-minimal second moment forces overlap with every translate.
    This is a counting statement about finite maps. -/
namespace LatticePost.Density
open Classical PointMass ClassicalGame Fork
noncomputable section
variable {X Y : Type} {n m : Nat}

def corr (xs : List X) (f g : X → Y) :=
  total xs fun x => total xs fun y => bit (f x = g y)

def fiber (xs : List X) (f : X → Y) (y : Y) :=
  total xs fun x => bit (f x = y)

private theorem mass (xs : List X) (ys : Space Y m) (f : X → Y) :
    total ys.xs (fiber xs f) = xs.length := by
  unfold fiber
  rw [commute]
  have h (x : X) : total ys.xs (fun y => bit (f x = y)) = 1 := by
    simpa only [Nat.mul_one] using single ys (f x) (fun _ => 1)
  simp only [h,constant,Nat.mul_one]

private theorem moment (xs : List X) (ys : Space Y m) (f g : X → Y) :
    total ys.xs (fun y => fiber xs f y * fiber xs g y) = corr xs f g := by
  simp only [fiber,scale]
  rw [commute]
  apply eqSum
  intro x
  apply Eq.trans (single ys (f x) (fun y => fiber xs g y))
  unfold fiber
  exact eqSum _ (fun y => by simp [bit,eq_comm])

/-- For a map into m points the collision count is at least n²/m.
    Only injectivity of the target translation is required here. -/
theorem overlap (xs : Space X n) (ys : Space Y m) (f : X → Y)
    (shift : Y → Y) (inj : ∀ x y, shift x = shift y → x = y) :
    2*n^2 ≤ m*(corr xs.xs f f + corr xs.xs f (shift ∘ f)) := by
  let a := fiber xs.xs f
  let b := fiber xs.xs (shift ∘ f)
  have bound := squareSum ys.xs (fun y => a y + b y)
  have m₁ : total ys.xs a = n := (mass _ _ _).trans xs.size
  have m₂ : total ys.xs b = n := (mass _ _ _).trans xs.size
  have cross (y : Y) : (a y + b y)^2 =
      a y*a y + a y*b y + (a y*b y + b y*b y) := by
    rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm (b y) (a y)]
  have last : corr xs.xs (shift ∘ f) (shift ∘ f) = corr xs.xs f f := by
    apply eqSum
    intro x
    apply eqSum
    intro y
    have e : shift (f x) = shift (f y) ↔ f x = f y := ⟨inj _ _,congrArg _⟩
    simp [bit,e]
  rw [plus,m₁,m₂,ys.size] at bound
  simp only [cross,plus] at bound
  unfold a b at bound
  rw [moment,moment,moment,last] at bound
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add] at bound ⊢
  omega

theorem minimum (xs : Space X n) (ys : Space Y m) (f : X → Y) :
    n^2 ≤ m*corr xs.xs f f := by
  have h := squareSum ys.xs (fiber xs.xs f)
  rw [mass,xs.size,ys.size] at h
  simpa only [Nat.pow_two,moment] using h

/-- If the mean collision count is within a factor 1 + 1/k of the
    minimum, fewer than 2/k of settings can exceed 3/2 of the minimum. -/
theorem upperTail {A : Type} (as : List A) (cost : A → Nat) (base k : Nat)
    (low : ∀ a, base ≤ cost a)
    (avg : total as cost*k < as.length*base*(k+1)) :
    total as (fun a => bit (3*base ≤ 2*cost a))*k < 2*as.length := by
  have each (a : A) : bit (3*base ≤ 2*cost a)*base + 2*base ≤ 2*cost a := by
    have := low a
    unfold bit
    split <;> simp only [Nat.one_mul,Nat.zero_mul] <;> omega
  have b := monotone as each
  rw [plus,← scale,constant,← scaleL] at b
  have c := Nat.mul_le_mul_right k b
  rw [Nat.add_mul,Nat.mul_assoc 2] at c
  rw [Nat.mul_add,Nat.mul_one] at avg
  rw [Nat.mul_right_comm _ base k,Nat.mul_left_comm _ 2] at c
  rw [Nat.mul_assoc 2 (as.length*base)] at c
  apply Nat.lt_of_mul_lt_mul_right (a := base)
  rw [Nat.mul_assoc 2]
  omega

#print axioms overlap
#print axioms minimum
#print axioms upperTail

end
end LatticePost.Density
