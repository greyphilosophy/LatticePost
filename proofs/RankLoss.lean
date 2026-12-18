import RootFibers

/-! Average the two alternatives over independent short keys and box
    responses, union over all roots, then average over the matrix. -/
namespace LatticePost.Completion
open PointMass
open ClassicalGame (prodSum scaleL)
open Classical
noncomputable section
set_option maxHeartbeats 900000
variable {X Y Z : Type} {n m k C : Nat}

theorem perRoot (a : Space X n) (b : Space Y m) (x : X → Evaluations C)
    (z : Y → Evaluations C) (A B : Nat) (j : Transform.Index)
    (zero : A * total a.xs (fun u => bit (vanishes (x u) j)) ≤ n)
    (line : ∀ u, ¬vanishes (x u) j →
      B * total b.xs (fun v => bit (¬independentAt (x u) (z v) j)) ≤ m) :
    A*B*total (product a b).xs (fun p => bit (¬independentAt (x p.1) (z p.2) j)) ≤
      (product a b).xs.length * (A+B) := by
  let lost := fun u => total b.xs (fun v => bit (¬independentAt (x u) (z v) j))
  have each (u) : B * lost u ≤ m + bit (vanishes (x u) j) * (m*B) := by
    by_cases bad : vanishes (x u) j
    · have le : lost u ≤ m := by
        rw [← b.size,← Nat.mul_one b.xs.length,← constant]
        apply monotone
        intro v; unfold bit; split <;> decide
      rw [bit,if_pos bad,Nat.one_mul,Nat.mul_comm m B]
      exact Nat.le_trans (Nat.mul_le_mul_left _ le) (Nat.le_add_left _ _)
    · exact Nat.le_trans (line u bad) (Nat.le_add_right _ _)
  have h := monotone a.xs each
  rw [← scaleL,plus,constant,a.size,← scale] at h
  rw [prodSum,Nat.mul_assoc,(product a b).size]
  refine Nat.le_trans (Nat.mul_le_mul_left A h) ?_
  rw [Nat.mul_add,Nat.mul_add (n*m),← Nat.mul_assoc A (total _ _)]
  exact Nat.add_le_add (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul_right (m*B) zero) (Nat.le_of_eq (by ac_rfl)))

theorem rankLoss (a : Space X n) (b : Space Y m) (x : X → Evaluations C)
    (z : Y → Evaluations C) (A B : Nat)
    (budget : 1000*256*(B+A) < B*A)
    (zero : ∀ j, A * total a.xs (fun u => bit (vanishes (x u) j)) ≤ n)
    (line : ∀ j u, ¬vanishes (x u) j →
      B * total b.xs (fun v => bit (¬independentAt (x u) (z v) j)) ≤ m) :
    999*(product a b).xs.length ≤
      1000*total (product a b).xs (fun p => bit (fullRank (x p.1) (z p.2))) := by
  let ps := (product a b).xs
  let good := fun p : X × Y => fullRank (x p.1) (z p.2)
  let cost := fun p : X × Y => fun j => bit (¬independentAt (x p.1) (z p.2) j)
  have all := combineCosts ps cost (A*B) (A+B)
    (fun j => perRoot a b x z A B j (zero j) (line j))
  have step (p) : 1 ≤ bit (good p) + total (digits 256).xs (cost p) := by
    by_cases ok : good p
    · simp [bit,ok]
    obtain ⟨j,h⟩ := Classical.not_forall.mp ok
    have one : cost p j = 1 := if_pos h
    exact Nat.le_trans (Nat.le_of_eq one.symm) (Nat.le_trans
      (termLe (digits 256).xs (cost p) ((digits 256).all j)) (Nat.le_add_left _ _))
  have h := monotone ps step
  rw [constant,Nat.mul_one,plus] at h
  have le := Nat.mul_le_mul_left (1000*(A*B)) h
  have limit : 1000*(256*(A+B)) ≤ A*B :=
    Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans (Nat.le_of_lt budget) (Nat.le_of_eq (Nat.mul_comm _ _)))
  have totalBad := Nat.mul_le_mul_left 1000 all
  rw [Nat.mul_left_comm 1000 ps.length] at totalBad
  have bad := Nat.le_trans totalBad (Nat.mul_le_mul_left ps.length limit)
  have pos : 0 < A*B := by rw [Nat.mul_comm]; omega
  rw [Nat.mul_add,Nat.mul_assoc,Nat.mul_assoc 1000 (A*B),Nat.mul_assoc 1000 (A*B)] at le
  rw [Nat.mul_comm ps.length] at bad
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm,Nat.mul_left_comm (A*B) 1000]
  change 999*(A*B*ps.length) ≤ 1000*(A*B*total ps (fun p => bit (good p)))
  omega

theorem jointPost {floor rate : Nat} (ps : Space X n) (a : Space Y m)
    (ok : X → Prop) [DecidablePred ok] (hit : X → Y → Prop)
    (many : 999*ps.xs.length ≤ 1000*total ps.xs (fun x => bit (ok x)))
    (margin : rate*1000 ≤ 999*floor)
    (each : ∀ x, ok x → floor*m ≤ 1000*total a.xs (fun y => bit (hit x y))) :
    rate * n * m ≤ 1000 * total ps.xs (fun x => total a.xs (fun y => bit (hit x y))) := by
  have cost (x) : bit (ok x) * (floor*m) ≤ 1000*total a.xs (fun y => bit (hit x y)) := by
    by_cases h : ok x
    · rw [bit,if_pos h,Nat.one_mul]
      exact each x h
    · simp [bit,h]
  have sum := monotone ps.xs cost
  rw [← scale,← scaleL] at sum
  rw [ps.size] at many
  have h := Nat.mul_le_mul_right (floor*m) many
  rw [Nat.mul_assoc 1000] at h
  have combined := Nat.le_trans h (Nat.mul_le_mul_left 1000 sum)
  rw [show 999*n*(floor*m) = (999*floor)*(n*m) by ac_rfl] at combined
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000 by decide)
  refine Nat.le_trans ?_ combined
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right (n*m) margin)

#print axioms perRoot
#print axioms rankLoss
#print axioms jointPost
end
end LatticePost.Completion
