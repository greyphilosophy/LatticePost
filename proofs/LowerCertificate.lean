import LowerGrid

/-! A lower certificate prices both the retained mass and the shared
    lookup allowance before rounding to a decimal. All counts are natural.
    In the ideal experiment use unit retention. -/
namespace LatticePost.Completion.Lower
set_option maxHeartbeats 1500000

/-- Clear the grid scale, using the exact geometric numerator W
    and denominator Q. The factor c includes retained mass. -/
theorem exactPrice {u Q W l E p fee a c : Nat}
    (pos : 0 < u) (low : l*Q ≤ u*W)
    (check : a*(1000*E*u) + c*(1000*fee*u) ≤ c*(E*p*l)) :
    a*(1000*Q*E) + c*(1000*Q*fee) ≤ c*(E*p*W) := by
  apply Nat.le_of_mul_le_mul_left _ pos
  have h := Nat.mul_le_mul_right Q check
  rw [Nat.add_mul] at h
  rw [Nat.mul_add u]
  refine Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h ?_)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul_left (c*(E*p)) low) (Nat.le_of_eq (by ac_rfl)))

/-- X counts all buffer schedules and R the retained schedules, with
    X*T ≤ R*B. P is the ideal population and F the scaled success count. -/
theorem price {Q W E p fee B T X R P F digits places : Nat}
    (qp : 0 < Q) (ep : 0 < E) (tp : 0 < T)
    (keep : X*T ≤ R*B)
    (check : (digits*B)*(1000*Q*E) + (T*places)*(1000*Q*fee) ≤
      (T*places)*(E*p*W))
    (law : R*(E*(p*W*P)) ≤ (1000*Q*E)*F + R*(1000*Q*(fee*P))) :
    X*P*digits ≤ places*F := by
  have h := Nat.mul_le_mul_left (R*P) check
  rw [Nat.mul_add] at h
  have t := Nat.mul_le_mul_left (T*places) law
  rw [Nat.mul_add] at t
  have pay : R*P*((digits*B)*(1000*Q*E)) ≤ T*places*((1000*Q*E)*F) := by
    apply Nat.le_of_add_le_add_right
      (b := R*P*((T*places)*(1000*Q*fee)))
    exact Nat.le_trans h (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans t (Nat.le_of_eq (by ac_rfl))))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos tp (Nat.mul_pos
    (Nat.mul_pos (show 0 < 1000 by decide) qp) ep))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (P*digits*(1000*Q*E)) keep)
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans pay (Nat.le_of_eq (by ac_rfl)))))

#print axioms exactPrice
#print axioms price
end LatticePost.Completion.Lower
