import WordArithmetic

/-! Arithmetic facts imported into the WP integer model. Casts are modeled by integer
    remainder. The bit operands are restricted to naturals. The correspondence of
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

theorem half_nat (x : Nat) : x >>> 1 = x/2 := Nat.shiftRight_eq_div_pow x 1

theorem double_nat (x : Nat) : x <<< 1 = 2*x := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

theorem even_mask (x : Nat) (h : x < 4294967296) :
    4294967294 &&& x = 2 * (x/2) := by
  have hdiv : (4294967294 &&& x)/2 = x/2 := by
    rw [Nat.and_div_two, Nat.and_comm]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 31) (by omega)
  have hmod : (4294967294 &&& x)%2 = 0 := by
    change (4294967294 &&& x)%2^1 = 0
    rw [Nat.and_mod_two_pow]
    exact Nat.zero_and _
  omega

theorem top_bit (x : Nat) (h : x < 4294967296) :
    x >>> 31 = if x < 2147483648 then 0 else 1 := by
  rw [Nat.shiftRight_eq_div_pow]
  split <;> omega

theorem div31 (x : Nat) : x >>> 31 = x/2147483648 :=
  Nat.shiftRight_eq_div_pow x 31

theorem byte_mask (x : Nat) (h : x < 256) : 255 &&& x = x := by
  rw [Nat.and_comm]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 8) h

theorem full_mask (x y : Nat) (h : x < 4294967296)
    (lo : 4294967294 < y) (hi : y < 4294967296) : x &&& y = x := by
  rw [show y = 4294967295 by omega]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 32) h

theorem neg_cast (x : Int) (lo : -4294967296 ≤ x) (hi : x < 0) :
    x % 4294967296 = x + 4294967296 := by omega

theorem pos_cast (x : Int) (lo : 4294967296 ≤ x) (hi : x < 8589934592) :
    x % 4294967296 = x - 4294967296 := by omega

open LatticePost.Reference

theorem estimate (x s t : Nat) (h : x < 4294967296) (lo : 1 < s)
    (_hi : s ≤ 1048576) (ht : t = 4294967296/s) :
    (0 ≤ x*t ∧ x*t < 18446744073709551616) ∧
    (0 ≤ (x*t) >>> 32 ∧ (x*t) >>> 32 < 4294967296) ∧
    ((x*t) >>> 32)*s ≤ x ∧ x < ((x*t) >>> 32)*s + 2*s := by
  subst t
  have word : x < base32 := h
  obtain ⟨_,prod,_,g,_,_⟩ := fitsWords ⟨x,word⟩ lo
  obtain ⟨lower,upper⟩ := LatticePost.Reference.estimate word (by omega : 0 < s)
  rw [Nat.add_mul] at upper
  rw [Nat.shiftRight_eq_div_pow]
  exact ⟨⟨Nat.zero_le _,prod⟩,⟨Nat.zero_le _,g⟩,lower,upper⟩

theorem combine20 (a b : Nat) (ha : a < 1048576) (hb : b < 1048576) :
    0 ≤ a ||| b ∧ a ||| b < 1048576 :=
  ⟨Nat.zero_le _, Nat.or_lt_two_pow (n := 20) ha hb⟩

#print axioms estimate
#print axioms combine20
#print axioms top_bit
#print axioms div31
#print axioms byte_mask
#print axioms full_mask
#print axioms neg_cast
#print axioms pos_cast
#print axioms half_nat
#print axioms double_nat
#print axioms even_mask
#print axioms offset_bound
#print axioms mask_bound
#print axioms shift20
#print axioms shr_nat
end LatticePost.SourceFlow.WordFacts
