/-! Arithmetic facts imported into the WP integer model. ACSL hypotheses
    restrict the operands below to natural numbers. The correspondence of
    ACSL bit operations to these Lean definitions is a manual boundary. -/
namespace LatticePost.SourceFlow.WordFacts

theorem offset_bound (x : Nat) : 7 &&& x = x % 8 := by
  rw [Nat.and_comm]
  exact Nat.and_two_pow_sub_one_eq_mod x 3

theorem mask_bound (x y : Nat) :
    (0 ≤ x &&& y ∧ x &&& y ≤ x) ∧ x &&& y ≤ y :=
  ⟨⟨Nat.zero_le _, Nat.and_le_left⟩, Nat.and_le_right⟩

theorem shift20 (b : Nat) (_lo : 1 ≤ b) (hi : b ≤ 20) :
    1 ≤ 1 <<< b ∧ 1 <<< b ≤ 1048576 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact ⟨Nat.pow_pos (by decide), Nat.pow_le_pow_right (by decide) hi⟩

theorem shr_nat (x b : Nat) : 0 ≤ x >>> b := Nat.zero_le _

#print axioms offset_bound
#print axioms mask_bound
#print axioms shift20
#print axioms shr_nat
end LatticePost.SourceFlow.WordFacts
