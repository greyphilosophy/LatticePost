import SignerCount

/-! Convexity of natural powers, with the denominator cleared.
    Applies to success rates that vary with a shared random table. -/
namespace LatticePost.Completion.Guard
open PointMass
open ClassicalGame (scaleL)

private theorem mix {a b x y : Nat} (ab : a ≤ b) (xy : x ≤ y) :
    a*y + b*x ≤ a*x + b*y := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ab
  have h := Nat.mul_le_mul_left u xy
  simp only [Nat.add_mul]
  omega

theorem tangent (x y n : Nat) :
    (n+1)*x*y^n ≤ x^(n+1)+n*y^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have cross : x^(n+1)*y + y^(n+1)*x ≤ x^(n+1)*x + y^(n+1)*y := by
      rcases Nat.le_total x y with le|le
      · exact mix (Nat.pow_le_pow_left le _) le
      · have h := mix (Nat.pow_le_pow_left le (n+1)) le
        omega
    have h := Nat.mul_le_mul_right y ih
    rw [Nat.add_mul (x^(n+1)) _ y,Nat.mul_assoc ((n+1)*x),← Nat.pow_succ,Nat.mul_assoc n,show n.succ = n+1 from rfl] at h
    rw [Nat.succ_mul (n+1),Nat.add_mul,Nat.mul_comm x (y^(n+1)),
      Nat.succ_mul n (y^(n+1+1)),Nat.pow_succ x (n+1),Nat.pow_succ y (n+1)]
    omega

theorem averagePower {X : Type} (xs : List X) (f : X → Nat) (y : Nat)
    (mean : xs.length*y ≤ total xs f) (t : Nat) :
    xs.length*y^t ≤ total xs (fun x => f x ^ t) := by
  cases t with
  | zero => simp [constant]
  | succ n =>
    have h := monotone xs (fun x => tangent (f x) y n)
    rw [← scale,← scaleL,plus,constant] at h
    have m := Nat.mul_le_mul_right (y^n) (Nat.mul_le_mul_left (n+1) mean)
    have e : (n+1)*(xs.length*y)*y^n =
        xs.length*y^(n+1)+xs.length*(n*y^(n+1)) := by
      rw [Nat.succ_mul,Nat.add_mul,Nat.pow_succ]
      ac_rfl
    rw [e] at m
    omega

#print axioms tangent
#print axioms averagePower
end LatticePost.Completion.Guard
