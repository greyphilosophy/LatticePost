import DrawVolume

/-! Union bound for a capped honest request, including ordinary retries,
    short draws and unused tape suffixes. -/
namespace LatticePost.Reference.Support
open Signer PointMass
variable {X α : Type}

theorem capped (xs : List X) (pad : X) (f : X → Event α) (d v : Nat)
    (rate : total xs (fun x => yes (f x)) * d ≤ xs.length * v) (k : Nat) :
    score xs pad released f k * d ≤ k * v * xs.length^k := by
  induction k with
  | zero => simp [score,tapes,total,paid,run,released]
  | succ k ih =>
    rw [recurrence,Nat.add_mul,Nat.mul_right_comm _ (xs.length^k),
      Nat.mul_assoc _ (score _ _ _ _ _)]
    refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ rate)
      (Nat.mul_le_mul (Sequence.retryBound xs f) ih)) ?_
    rw [Nat.succ_mul,Nat.add_mul,Nat.pow_succ,Nat.mul_comm (xs.length^k)]
    exact Nat.le_of_eq (by ac_rfl)

theorem rare (xs : List X) (nonempty : 0 < xs.length) (pad : X) (f : X → Event α)
    (d v : Nat)
    (rate : total xs (fun x => yes (f x)) * d ≤ xs.length * v)
    (k cap bits : Nat) (le : k ≤ cap) (small : cap * v * 2^bits < d) :
    score xs pad released f k * 2^bits < xs.length^k := by
  apply Nat.lt_of_mul_lt_mul_right (a := d)
  rw [Nat.mul_right_comm,Nat.mul_comm (xs.length^k)]
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (capped xs pad f d v rate k)) ?_
  rw [Nat.mul_right_comm]
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right v le)) small)
    (Nat.pow_pos nonempty)

#print axioms capped
#print axioms rare
end LatticePost.Reference.Support
