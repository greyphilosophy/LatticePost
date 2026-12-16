import IdealFork

/-! Sufficient conditions for two classical assurance tests. All quantities
    are counts. There is no computational hardness or runtime axiom. -/
namespace LatticePost.Fork.Ideal
open ClassicalGame PointMass Forgery
noncomputable section
set_option exponentiation.threshold 30000

/-- The SIS solver uses L settings and two tables of size t.
    Allocate 1/K to the challenge and 4/K to the square root. -/
theorem targetBudget {z q l t s a p k : Nat} (pos : 0 < a)
    (fork : (z*a - q*t*l*p)^2 ≤ l*(q*s)*a^2)
    (peak : q*k*p ≤ a) (sis : q*s*k^2 ≤ 16*l*t^2) :
    z*k ≤ 5*(l*t) := by
  have root : (z*a - q*t*l*p)*k ≤ 4*(l*t)*a := by
    apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
    rw [Nat.mul_pow]
    calc
      _ ≤ l*(q*s)*a^2*k^2 := Nat.mul_le_mul_right _ fork
      _ = l*(q*s*k^2)*a^2 := by ac_rfl
      _ ≤ l*(16*l*t^2)*a^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sis)
      _ = (4*(l*t)*a)^2 := by
        simp only [Nat.mul_pow, show (4:Nat)^2 = 16 from rfl]
        simp only [Nat.pow_two]
        ac_rfl
  have add : q*t*l*p*k ≤ l*t*a := by
    rw [show q*t*l*p*k = l*t*(q*k*p) by ac_rfl]
    exact Nat.mul_le_mul_left _ peak
  rw [Nat.sub_mul,Nat.mul_right_comm z a k] at root
  apply Nat.le_of_mul_le_mul_right (c := a) _ pos
  rw [Nat.mul_assoc 5]
  rw [Nat.mul_assoc 4] at root
  omega

private theorem simBudget {diff size cost k : Nat} (sim : claimed diff size cost)
    (cap : cost*k ≤ 2^2303) : diff*k ≤ size := by
  apply Nat.le_of_mul_le_mul_right (c := 2^2303) _ (by decide +kernel)
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (numericalCorollary sim))
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ cap

private theorem combine {actual adv coll z w l t cost k : Nat}
    (sim : claimed (actual - (adv + coll*w + z*w)) (l*t*w) cost)
    (cap : cost*k ≤ 2^2303) (mlwe : adv*k ≤ l*t*w)
    (digest : coll*k ≤ l*t) (target : z*k ≤ 5*(l*t)) :
    actual*k ≤ 8*(l*t*w) := by
  have d := simBudget sim cap
  rw [Nat.sub_mul,Nat.add_mul,Nat.add_mul,Nat.mul_right_comm coll w k,
    Nat.mul_right_comm z w k] at d
  have h := Nat.mul_le_mul_right w digest
  have g := Nat.mul_le_mul_right w target
  rw [Nat.mul_assoc 5] at g
  omega

variable {qH qS n : Nat} (fs : Space Map49 n) (families : List (Family qH qS))

/-- The actual Theorem 3 advantage and solver counts. For K > 0 these
    conditions imply forgery probability at most 8/K. -/
theorem forgeryBudget (k : Nat) (pos : 0 < (games fs families).length)
    (sim : charge (qH+1) (512*qS)*k ≤ 2^2303)
    (peak : (qH+1)*k ≤ 2^225)
    (mlwe : let gs := games fs families
            advantage gs*k ≤ (settings gs).length*tableCount*9^2816)
    (digest : let gs := games fs families
              total gs collisionCount*k ≤ (settings gs).length*tableCount)
    (sis : let gs := games fs families
           (qH+1)*sisCount gs*k^2 ≤ 16*(settings gs).length*tableCount^2) :
    let gs := games fs families
    total gs honestCount*8380417^1536*k ≤ 8*((settings gs).length*tableCount*9^2816) := by
  obtain ⟨_,z,_,fork,loss⟩ := idealSISForgery fs families pos
  have p := parameters.2.2.1
  have a : 0 < D*R := Nat.lt_of_le_of_lt (Nat.zero_le _) p
  have b := Nat.le_trans (Nat.mul_le_mul_right (R+1) peak) (Nat.le_of_lt p)
  exact combine loss sim mlwe digest (targetBudget a fork b sis)

/-- Sufficient caps for both rows of the assessment. -/
private theorem caps {m k : Nat}
    (qh : qH+1 ≤ m) (qs : qS ≤ m)
    (h : charge m (512*m)*k ≤ 2^2303 ∧ m*k ≤ 2^225) :
    charge (qH+1) (512*qS)*k ≤ 2^2303 ∧ (qH+1)*k ≤ 2^225 := by
  have t := Nat.mul_le_mul_left 512 qs
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right k
    (Nat.mul_le_mul t (Nat.add_le_add (Nat.mul_le_mul_left 2 qh) t))) h.1,
    Nat.le_trans (Nat.mul_le_mul_right k qh) h.2⟩

/-- Use a bound on the solver probability at the maximum query count. -/
private theorem reserve {q s l t k m b : Nat}
    (hq : q ≤ m) (scale : m*k^2 = 16*b) (hs : s*b ≤ l*t^2) :
    q*s*k^2 ≤ 16*l*t^2 := by
  calc
    _ ≤ m*s*k^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq)
    _ = s*(m*k^2) := by ac_rfl
    _ = 16*(s*b) := by rw [scale]; ac_rfl
    _ ≤ 16*(l*t^2) := Nat.mul_le_mul_left _ hs
    _ = _ := by rw [Nat.mul_assoc]

/-- A fixed probability of at most 2⁻¹²⁸ at Q, qS ≤ 2⁶⁴. -/
theorem smallProbability
    (pos : 0 < (games fs families).length)
    (qh : qH+1 ≤ 2^64) (qs : qS ≤ 2^64)
    (mlwe : let gs := games fs families
            advantage gs*2^131 ≤ (settings gs).length*tableCount*9^2816)
    (digest : let gs := games fs families
              total gs collisionCount*2^131 ≤ (settings gs).length*tableCount)
    (sis : let gs := games fs families
           sisCount gs*2^322 ≤ (settings gs).length*tableCount^2) :
    let gs := games fs families
    total gs honestCount*8380417^1536*2^128 ≤ (settings gs).length*tableCount*9^2816 := by
  have c := caps (k := 2^131) qh qs (by decide +kernel)
  have h := forgeryBudget fs families (2^131) pos c.1 c.2 mlwe digest
    (reserve (b := 2^322) qh (by decide +kernel) sis)
  apply Nat.le_of_mul_le_mul_left (c := 8) _ (by decide)
  rw [Nat.mul_left_comm, show 8*2^128 = (2:Nat)^131 by decide +kernel]
  exact h

/-- A fixed probability of at most 1/2 at Q, qS ≤ 2¹²⁸.
    There is no relation between query counts and work in this theorem. -/
theorem halfSuccess
    (pos : 0 < (games fs families).length)
    (qh : qH+1 ≤ 2^128) (qs : qS ≤ 2^128)
    (mlwe : let gs := games fs families
            advantage gs*2^4 ≤ (settings gs).length*tableCount*9^2816)
    (digest : let gs := games fs families
              total gs collisionCount*2^4 ≤ (settings gs).length*tableCount)
    (sis : let gs := games fs families
           sisCount gs*2^132 ≤ (settings gs).length*tableCount^2) :
    let gs := games fs families
    total gs honestCount*8380417^1536*2 ≤ (settings gs).length*tableCount*9^2816 := by
  have c := caps (k := 2^4) qh qs (by decide +kernel)
  have h := forgeryBudget fs families (2^4) pos c.1 c.2 mlwe digest
    (reserve (b := 2^132) qh (by decide +kernel) sis)
  apply Nat.le_of_mul_le_mul_left (c := 8) _ (by decide)
  rw [Nat.mul_left_comm, show 8*2 = (2:Nat)^4 by decide +kernel]
  exact h

#print axioms targetBudget
#print axioms forgeryBudget
#print axioms smallProbability
#print axioms halfSuccess

end
end LatticePost.Fork.Ideal
