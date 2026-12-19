import SetupLaw

/-! Transfer a one-coordinate shortage count to an entire finite
    table by exchange with a fresh coordinate and a union bound. -/
namespace LatticePost.Reference.Setup
open PointMass ClassicalGame Classical
variable {X Y : Type} {a b p : Nat}

theorem commute (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    (total xs fun x => total ys (f x)) = total ys fun y => total xs (fun x => f x y) := by
  induction xs with
  | nil => simp [total,constant]
  | cons x xs ih => rw [total,ih]; simp only [total,plus]

def switch [DecidableEq X] (i : X) (z : (X → Y) × Y) : (X → Y) × Y :=
  (fun j => if i = j then z.2 else z.1 j,z.1 i)

theorem twice [DecidableEq X] (i : X) (z : (X → Y) × Y) : switch i (switch i z) = z := by
  apply Prod.ext
  · funext j
    by_cases h : i = j <;> simp [switch,h]
  · simp [switch]

theorem coordinate (keys : Space (X → Y) a) (values : Space Y b) (i : X) (f : Y → Nat) :
    b * total keys.xs (fun t => f (t i)) = a * total values.xs f := by
  have h := exchange keys values (switch i) (twice i) (fun z => f z.2)
  simp only [switch,constant,Space.size,← scaleL] at h
  exact h

theorem union (domain : Space X p) (keys : Space (X → Y) a) (values : Space Y b)
    (event : Y → Nat) (failure : (X → Y) → Nat)
    (cover : ∀ t, failure t ≤ total domain.xs (fun i => event (t i))) :
    b * total keys.xs failure ≤ p * (a * total values.xs event) := by
  have h := Nat.mul_le_mul_left b (monotone keys.xs cover)
  rw [commute keys.xs domain.xs (fun t i => event (t i)),scaleL domain.xs] at h
  simp only [coordinate keys values _ event,constant,Space.size] at h
  exact h

theorem risk (domain : Space X p) (keys : Space (X → Y) a) (values : Space Y b)
    (nonempty : 0 < b) (event : Y → Nat) (failure : (X → Y) → Nat)
    (cover : ∀ t, failure t ≤ total domain.xs (fun i => event (t i)))
    (den : Nat) (bound : p * total values.xs event * den ≤ b) :
    total keys.xs failure * den ≤ a := by
  apply Nat.le_of_mul_le_mul_left _ nonempty
  rw [← Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_right den (union domain keys values event failure cover)) ?_
  rw [Nat.mul_left_comm p a,Nat.mul_assoc a,Nat.mul_comm b a]
  exact Nat.mul_le_mul_left _ bound

#print axioms coordinate
#print axioms risk
end LatticePost.Reference.Setup
