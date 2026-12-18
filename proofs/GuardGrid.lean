import GuardMass

/-! A directed rounding certificate for powers of two. At each step
    round the no-release term down, so its complement rounds up. -/
namespace LatticePost.Completion.Guard

def floorPower (u D x : Nat) : Nat → Nat
  | 0 => u*x / D
  | n+1 => let y := floorPower u D x n; y*y / u

theorem squareFloor {u D x y : Nat} (pos : 0 < u) (le : y*D ≤ u*x) :
    (y*y/u)*(D*D) ≤ u*(x*x) := by
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)) ?_
  rw [Nat.mul_mul_mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul le le) (Nat.le_of_eq (by ac_rfl))

theorem rounded (u D x : Nat) (pos : 0 < u) (n : Nat) :
    floorPower u D x n * D^(2^n) ≤ u*x^(2^n) := by
  induction n with
  | zero =>
    simp only [floorPower,Nat.pow_zero,Nat.pow_one]
    exact Nat.div_mul_le_self _ _
  | succ n ih =>
    rw [floorPower,Nat.pow_succ 2,Nat.pow_mul,Nat.pow_mul,Nat.pow_two,Nat.pow_two]
    exact squareFloor pos ih

def ceiling (u D G n : Nat) := u - floorPower u D (D-G) n

theorem grid {u D G : Nat} (pos : 0 < u) (gate : G ≤ D) (n : Nat) :
    u*wins D G (D-G) (2^n) ≤ ceiling u D G n * D^(2^n) := by
  have part := congrArg (u * ·) (complement gate (2^n))
  dsimp only at part
  rw [Nat.mul_add] at part
  have low := rounded u D (D-G) pos n
  rw [ceiling,Nat.sub_mul]
  omega

theorem certificate {u D G n c population value : Nat}
    (pos : 0 < u) (den : 0 < D) (gate : G ≤ D)
    (theory : D^(2^n)*value ≤ population*wins D G (D-G) (2^n))
    (check : ceiling u D G n ≤ c) :
    u*value ≤ population*c := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2^n) den)
  have h := Nat.mul_le_mul_left u theory
  have a := Nat.mul_le_mul_left population (grid pos gate n)
  have b := Nat.mul_le_mul_left population (Nat.mul_le_mul_right (D^(2^n)) check)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans a (Nat.le_trans b (Nat.le_of_eq (by ac_rfl))))))

#print axioms rounded
#print axioms grid
#print axioms certificate
end LatticePost.Completion.Guard
