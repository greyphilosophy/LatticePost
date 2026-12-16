import DirectForgery

/-! Conditional small-probability and constant-success results. No
    computational assumption is introduced as a Lean axiom. -/
namespace LatticePost.Direct
open Classical PointMass ClassicalGame Transform Bounds Forgery Fork Fork.Ideal
noncomputable section
set_option exponentiation.threshold 30000

private theorem allocate {z ml dg poly c v m k t r w h loss : Nat}
    (pc : 0 < c) (pv : 0 < v) (pm : 0 < m)
    (bound : z*c*v*m ≤ ((ml+dg*w)*c+t*r*w*h)*v*m +
      r*(poly*m+t*(v*loss))*w*c)
    (sim : h*k ≤ c) (adv : ml*k ≤ t*r*w) (digest : dg*k ≤ t*r)
    (solver : poly*k ≤ 4*(t*v)) (extra : loss*k ≤ m) :
    z*k ≤ 8*(t*r*w) := by
  have first : ((ml+dg*w)*c+t*r*w*h)*k ≤ 3*(t*r*w)*c := by
    have one := Nat.mul_le_mul_right w digest
    have two : (ml+dg*w)*k ≤ 2*(t*r*w) := by
      rw [Nat.add_mul,Nat.mul_right_comm dg w]
      omega
    rw [Nat.add_mul,Nat.mul_right_comm _ c k,Nat.mul_assoc (t*r*w)]
    refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right c two)
      (Nat.mul_le_mul_left (t*r*w) sim)) ?_
    rw [Nat.mul_assoc 2,Nat.mul_assoc 3]
    omega
  have second : (poly*m+t*(v*loss))*k ≤ 5*(t*v)*m := by
    rw [Nat.add_mul,Nat.mul_right_comm poly m,← Nat.mul_assoc t v,Nat.mul_assoc (t*v)]
    refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right m solver)
      (Nat.mul_le_mul_left (t*v) extra)) ?_
    rw [Nat.mul_assoc 4,Nat.mul_assoc 5]
    omega
  apply Nat.le_of_mul_le_mul_right (c := c*v*m) _ (Nat.mul_pos (Nat.mul_pos pc pv) pm)
  refine Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul_right k bound) ?_)
  rw [Nat.add_mul]
  have left := Nat.mul_le_mul_right m (Nat.mul_le_mul_right v first)
  have right := Nat.mul_le_mul_right c (Nat.mul_le_mul_right w (Nat.mul_le_mul_left r second))
  have e (x y : Nat) : (x*v*m + r*y*w*c)*k = x*k*v*m+r*(y*k)*w*c := by
    rw [Nat.add_mul]
    ac_rfl
  rw [← Nat.add_mul,e]
  refine Nat.le_trans (Nat.add_le_add left right) ?_
  rw [show (8:Nat) = 3+5 by decide,Nat.add_mul,Nat.add_mul]
  exact Nat.le_of_eq (by ac_rfl)

variable {q s f n l : Nat} (fs : Space Map49 n) (js : Space J l)
    (rs : List (Restricted q s f))

theorem budget (k : Nat) (nf : 0 < n) (nj : 0 < l) (nr : 0 < rs.length)
    (sim : charge (q+1) (512*s)*k ≤ 2^2303)
    (seed : Bridge.loss (q+1) f*k ≤ M)
    (mlwe : advantage (gamesFor fs rs)*k ≤ (casesFor rs).length*(tableCount*n)*9^2816)
    (digest : total (gamesFor fs rs) collisionCount*k ≤ (casesFor rs).length*(tableCount*n))
    (poly : total (casesFor rs) (polyWins js)*k ≤ 4*((casesFor rs).length*V q f l)) :
    total (gamesFor fs rs) honestCount*8380417^1536*k ≤
      8*((casesFor rs).length*(tableCount*n)*9^2816) := by
  obtain ⟨_,pv,h⟩ := directForgery fs js rs nf nj nr
  exact allocate (by decide +kernel : 0 < 2^2303) pv (by decide +kernel : 0 < M)
    h sim mlwe digest poly seed

private theorem caps {k t e : Nat} (qh : q+1 ≤ t) (qs : s ≤ t) (ef : f ≤ e)
    (numeric : charge t (512*t)*k ≤ 2^2303 ∧ t*(2*e+(t-1))*k ≤ 2*M) :
    charge (q+1) (512*s)*k ≤ 2^2303 ∧ Bridge.loss (q+1) f*k ≤ M := by
  have h := Nat.mul_le_mul_left 512 qs
  refine ⟨Nat.le_trans (Nat.mul_le_mul_right k
    (Nat.mul_le_mul h (Nat.add_le_add (Nat.mul_le_mul_left 2 qh) h))) numeric.1,?_⟩
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
  rw [← Nat.mul_assoc,Bridge.twiceLoss]
  exact Nat.le_trans (Nat.mul_le_mul_right k (Nat.mul_le_mul qh
    (Nat.add_le_add (Nat.mul_le_mul_left 2 ef) (Nat.sub_le_sub_right qh 1)))) numeric.2

private theorem polyScale {wins size k b : Nat} (eq : k = 4*b)
    (bound : wins*b ≤ size) : wins*k ≤ 4*size := by
  rw [eq,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ bound

theorem smallProbability (nf : 0 < n) (nj : 0 < l) (nr : 0 < rs.length)
    (qh : q+1 ≤ 2^64) (qs : s ≤ 2^64) (ef : f ≤ 2^74)
    (mlwe : advantage (gamesFor fs rs)*2^131 ≤ (casesFor rs).length*(tableCount*n)*9^2816)
    (digest : total (gamesFor fs rs) collisionCount*2^131 ≤ (casesFor rs).length*(tableCount*n))
    (poly : total (casesFor rs) (polyWins js)*2^129 ≤ (casesFor rs).length*V q f l) :
    total (gamesFor fs rs) honestCount*8380417^1536*2^128 ≤
      (casesFor rs).length*(tableCount*n)*9^2816 := by
  have c := caps (k := 2^131) qh qs ef (by decide +kernel)
  have h := budget fs js rs (2^131) nf nj nr c.1 c.2 mlwe digest
    (polyScale (b := 2^129) (by decide +kernel) poly)
  apply Nat.le_of_mul_le_mul_left (c := 8) _ (by decide)
  rw [Nat.mul_left_comm,show 8*2^128 = (2:Nat)^131 by decide +kernel]
  exact h

theorem halfSuccess (nf : 0 < n) (nj : 0 < l) (nr : 0 < rs.length)
    (qh : q+1 ≤ 2^128) (qs : s ≤ 2^128) (ef : f ≤ 2^138)
    (mlwe : advantage (gamesFor fs rs)*2^4 ≤ (casesFor rs).length*(tableCount*n)*9^2816)
    (digest : total (gamesFor fs rs) collisionCount*2^4 ≤ (casesFor rs).length*(tableCount*n))
    (poly : total (casesFor rs) (polyWins js)*2^2 ≤ (casesFor rs).length*V q f l) :
    total (gamesFor fs rs) honestCount*8380417^1536*2 ≤
      (casesFor rs).length*(tableCount*n)*9^2816 := by
  have c := caps (k := 2^4) qh qs ef (by decide +kernel)
  have h := budget fs js rs (2^4) nf nj nr c.1 c.2 mlwe digest
    (polyScale (b := 2^2) (by decide +kernel) poly)
  apply Nat.le_of_mul_le_mul_left (c := 8) _ (by decide)
  rw [Nat.mul_left_comm,show 8*2 = (2:Nat)^4 by decide +kernel]
  exact h

/-- A necessary parameter check for Theorem 2 of ePrint 2023/1968.
    The theorem itself is external. Even the smallest positive integer
    auxiliary noise does not meet its strict inequality at our radius. -/
theorem parameterCheck (eta : Nat) (pos : 0 < eta) :
    ¬ 2*724481*eta*256*(6+6) < 8380417/32 := by
  omega

theorem radiusLimit (gamma eta : Nat) (pos : 0 < eta)
    (fit : 2*gamma*eta*256*(6+6) < 8380417/32) : gamma ≤ 42 := by
  have h : 2*gamma*1 ≤ 2*gamma*eta := Nat.mul_le_mul_left _ pos
  omega

#print axioms budget
#print axioms smallProbability
#print axioms halfSuccess
#print axioms parameterCheck
#print axioms radiusLimit

end
end LatticePost.Direct
