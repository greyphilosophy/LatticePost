import PolynomialTarget

/-! Condition on the public sixth column. The right-hand sides in the
    direct game occupy very little of the uniform target space, even if
    every legal digit vector and every challenge is allowed. -/
namespace LatticePost.Density
open Classical PointMass ClassicalGame Transform Bounds Forgery Fork Fork.Ideal
noncomputable section
set_option exponentiation.threshold 40000

def targets := tuples 1536 8380417
def digits16 := tuples 1536 16

/-- The right-hand side for Az+u, in coefficient order. -/
def rhs (b : Relation) (w : Digits) (y : Output) : Relation := fun i =>
  residue (523776 * ((w i).val : Int) -
    flatten (fun r => action (Recovery.full b r) (encodeWord y).val) i)

def possible (b : Relation) (t : Relation) : Prop := ∃ p : Digits × Output, rhs b p.1 p.2 = t

theorem contained (b : Relation) (w : Digits) (y : Output) :
    possible b (rhs b w y) := ⟨(w,y),rfl⟩

private theorem imageBound {X Y : Type} {n m : Nat} (xs : Space X n) (ys : Space Y m)
    (g : X → Y) :
    total ys.xs (fun y => bit (∃ x, g x = y)) ≤ n := by
  have one (y : Y) :
      bit (∃ x, g x = y) ≤ total xs.xs (fun x => bit (g x = y)) := by
    by_cases h : ∃ x, g x = y
    · obtain ⟨x,e⟩ := h
      exact Nat.le_trans (by simp [bit,e]; split <;> decide) (termLe _ (fun x => bit (g x = y)) (xs.all x))
    · simp [bit,h]
  apply Nat.le_trans (monotone ys.xs one)
  rw [commute]
  have hit (x : X) : total ys.xs (fun y => bit (g x = y)) = 1 := by
    simpa only [Nat.mul_one] using single ys (g x) (fun _ => 1)
  simp only [hit,constant,xs.size,Nat.mul_one,Nat.le_refl]

def wordSpace : Space Output D := outputs

theorem support (b : Relation) :
    total targets.xs (fun t => bit (possible b t)) ≤ 16^1536 * D :=
  imageBound (product digits16 wordSpace) targets (fun p => rhs b p.1 p.2)

theorem fixedDigits (b : Relation) (w : Digits) :
    total targets.xs (fun t => bit (∃ y, rhs b w y = t)) ≤ D :=
  imageBound outputs targets (rhs b w)

theorem uniformMass (b : Relation) :
    total targets.xs (fun t => bit (possible b t)) * 2^28956 < 8380417^1536 := by
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (support b)) ?_
  apply (Nat.pow_lt_pow_iff_left (n := 3) (by decide)).mp
  apply Nat.lt_of_mul_lt_mul_left (a := 8*R^4)
  rw [Nat.mul_pow,Nat.mul_pow]
  have h : D^3 * (8*R^4) ≤ M^2 := by
    rw [Nat.mul_left_comm,← Nat.mul_assoc]
    exact parameters.2.1
  have k (u v w z : Nat) : u*(v*w*z) = v*(w*u)*z := by ac_rfl
  rw [k]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
  decide +kernel

#print axioms contained
#print axioms support
#print axioms fixedDigits
#print axioms uniformMass

end
end LatticePost.Density
