import GuardEntries

/-! Round the probability of missing the gate upwards at every squaring.
    Its complement is a lower bound on the geometric multiplier. -/
namespace LatticePost.Completion.Lower

def up (a d : Nat) := (a+(d-1))/d

theorem upBound (a : Nat) {d : Nat} (pos : 0 < d) : a ≤ up a d*d := by
  have h := Nat.mod_lt (a+(d-1)) pos
  have eq := Nat.div_add_mod (a+(d-1)) d
  rw [up,Nat.mul_comm]
  omega

def upperPower (u D x : Nat) : Nat → Nat
  | 0 => up (u*x) D
  | n+1 => let y := upperPower u D x n; up (y*y) u

theorem squareUp {u D x y : Nat} (pos : 0 < u) (le : u*x ≤ y*D) :
    u*(x*x) ≤ up (y*y) u*(D*D) := by
  apply Nat.le_of_mul_le_mul_left _ pos
  have h := Nat.mul_le_mul le le
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm y D] at h
  rw [← Nat.mul_assoc,← Nat.mul_assoc u (up _ _),Nat.mul_comm u (up _ _)]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (upBound _ pos))

theorem rounded (u D x : Nat) (pos : 0 < u) (den : 0 < D) (n : Nat) :
    u*x^(2^n) ≤ upperPower u D x n * D^(2^n) := by
  induction n with
  | zero =>
    simp only [upperPower,Nat.pow_zero,Nat.pow_one]
    exact upBound _ den
  | succ n ih =>
    rw [upperPower,Nat.pow_succ 2,Nat.pow_mul,Nat.pow_mul,Nat.pow_two,Nat.pow_two]
    exact squareUp pos ih

def lower (u D G n : Nat) := u - upperPower u D (D-G) n

theorem grid {u D G : Nat} (pos : 0 < u) (den : 0 < D) (gate : G ≤ D) (n : Nat) :
    lower u D G n * D^(2^n) ≤ u*wins D G (D-G) (2^n) := by
  have part := congrArg (u * ·) (Guard.complement gate (2^n))
  dsimp only at part
  rw [Nat.mul_add] at part
  have high := rounded u D (D-G) pos den n
  rw [lower,Nat.sub_mul]
  omega

/-! Include even the unused mask slots when bounding retained mass. -/
theorem padded {M K d : Nat} (subset : K ≤ M) (keep : M*(d-1) ≤ K*d) (t : Nat) :
    M^t * (d-t) ≤ K^t * d := by
  suffices h : M^t*d ≤ K^t*d + M^t*t by
    rw [Nat.mul_sub]
    omega
  rw [Nat.mul_sub,Nat.mul_one] at keep
  have single : M*d ≤ K*d + M := by omega
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc _ M d]
    refine Nat.le_trans (Nat.mul_le_mul_left _ single) ?_
    rw [Nat.mul_add,Nat.mul_succ (M^t*M)]
    have h := Nat.mul_le_mul_right K ih
    rw [Nat.add_mul] at h
    calc
      _ = M^t*d*K + M^t*M := by ac_rfl
      _ ≤ K^t*d*K + M^t*t*K + M^t*M := Nat.add_le_add_right h _
      _ ≤ K^t*d*K + M^t*t*M + M^t*M :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ subset) _) _
      _ = _ := by ac_rfl

theorem retention {X U M K b d : Nat} (table : X*(b-1) ≤ U*b)
    (subset : K ≤ M) (keep : M*(d-1) ≤ K*d) (t : Nat) :
    (X*M^t)*((b-1)*(d-t)) ≤ (U*K^t)*(b*d) := by
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm U]
  exact Nat.mul_le_mul table (padded subset keep t)

#print axioms grid
#print axioms retention
end LatticePost.Completion.Lower
