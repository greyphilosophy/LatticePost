import ScanBits
import SparseChallenge

/-! The little-endian sign word and each extracted coefficient. -/
namespace LatticePost.Reference.SignBuffer

def collect (s : Stream.Tape) (n : Nat) :=
  (List.range n).foldl (fun w k => w ||| ((s k).val <<< (8*k))) 0

theorem append (s : Stream.Tape) (n : Nat) :
    collect s (n+1) = collect s n ||| ((s n).val <<< (8*n)) := by
  rw [collect,List.range_succ,List.foldl_append]
  rfl

theorem fits (s : Stream.Tape) (n : Nat) : collect s n < 2^(8*n) := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [append]
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [Nat.shiftLeft_eq,Nat.mul_succ,Nat.add_comm (8*n),Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right (s n).isLt (Nat.two_pow_pos _)

theorem bitAt (s : Stream.Tape) (n i : Nat) (hi : i < 8*n) :
    (collect s n).testBit i = (s (i/8)).val.testBit (i%8) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [append,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases low : i < 8*n
    · rw [ih low,decide_eq_false (by omega : ¬i ≥ 8*n)]
      simp
    · have no := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (fits s n)
        (Nat.pow_le_pow_right (by decide) (by omega : 8*n ≤ i)))
      rw [no,decide_eq_true (by omega : i ≥ 8*n),show i/8 = n by omega,
        show i%8 = i-8*n by omega]
      simp

def read (s : Stream.Tape) (i : Nat) := ((collect s 8 >>> i) &&& 1)
def coefficient (s : Stream.Tape) (i : Nat) := 1+(8380417-2)*read s i

theorem flag (s : Stream.Tape) (i : Nat) (hi : i < 64) :
    read s i = ScanBits.flag (Stream.sign s i) := by
  have e := bitAt s 8 i hi
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq] at e
  change ((collect s 8 >>> i) &&& (2^1-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  simp only [Stream.sign,ScanBits.flag,beq_iff_eq]
  have h : collect s 8 / 2^i % 2 = 1 ↔ (s (i/8)).val / 2^(i%8) % 2 = 1 := by
    simpa only [decide_eq_true_eq] using (iff_of_eq (congrArg (· = true) e))
  split <;> change collect s 8 / 2^i % 2 = _ <;> omega

theorem signed (s : Stream.Tape) (i : Nat) (hi : i < 64) :
    coefficient s i = (Ball.value (Stream.sign s i)).val := by
  rw [coefficient,flag s i hi]
  cases Stream.sign s i <;> decide

theorem firstEight (s : Stream.Tape) (i : Nat) (hi : i < 64) :
    Stream.sign s i = Sign44.sign (Stream.first 8 s) i := by
  simp only [Stream.sign,Sign44.sign,Stream.first]
  rw [Nat.mod_eq_of_lt (by omega : i/8 < 8)]

#print axioms fits
#print axioms bitAt
#print axioms signed
#print axioms firstEight
end LatticePost.Reference.SignBuffer
