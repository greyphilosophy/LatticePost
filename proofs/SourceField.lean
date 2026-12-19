import LoopSource
import ReadField

/-! The source reader, including the conditional byte loads. Both the
    buffer size and the bit offset are supplied by the caller. -/
namespace LatticePost.Reference.CSource
open CValue Bits
open Seeded (Bytes)

theorem byteBound {b : Nat} (xs : Bytes b) (j : Nat) : read xs j < 256 := by
  unfold Bits.read
  split
  · exact Fin.isLt _
  · decide

theorem shifts {b : Nat} (xs : Bytes b) (j : Nat) :
    read xs j <<< 8 < 2^32 ∧ read xs j <<< 16 < 2^32 ∧ read xs j <<< 24 < 2^32 := by
  have bound := byteBound xs j
  simp only [Nat.shiftLeft_eq]
  omega

theorem windowBound {b : Nat} (xs : Bytes b) (j len : Nat) :
    window (read xs) j len < 2^32 := by
  have low : read xs j < 2^32 := Nat.lt_trans (byteBound xs j) (by decide)
  have mid := (shifts xs (j+1)).1
  have hi := (shifts xs (j+2)).2.1
  have pair : (if len > 8 then read xs j ||| (read xs (j+1) <<< 8) else read xs j) < 2^32 := by
    split
    · exact Nat.or_lt_two_pow low mid
    · exact low
  unfold window
  dsimp only
  split
  · exact Nat.or_lt_two_pow pair hi
  · exact pair

theorem fieldEq {bits i : Nat} (allowed : supported bits) (off : i*bits < 2^32)
    (f : Nat → Nat) : fieldRead f i bits = field f (i*bits) bits := by
  have lt : bits < 32 := by
    rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have sum := (widthBound allowed i).2
  have add : add32 bits (i*bits &&& 7) = (i*bits &&& 7)+bits := by
    rw [add32,skipEq,Nat.add_comm,Nat.mod_eq_of_lt (by omega)]
  have mask : sub32 (1 <<< bits) 1 = 2^bits-1 := by
    rw [Nat.one_shiftLeft,subExact (Nat.pow_lt_pow_right (by decide : 1 < 2) lt)
      (Nat.two_pow_pos _)]
  simp only [fieldRead,show mul32 i bits = i*bits from Nat.mod_eq_of_lt off,add,
    mask,decide_eq_true_eq,field,window,Nat.add_zero]

theorem readFieldEq {bits n b : Nat} (allowed : supported bits) (fit : n*bits ≤ 8*b)
    (size : n*bits < 2^32) (xs : Bytes b) (i : Fin n) :
    (∀ j, touches (i.val*bits) bits j → j < b) ∧
    fieldRead (read xs) i.val bits =
      (Wire.emit (2^bits) (Nat.two_pow_pos _) n (Wire.value xs) i).val := by
  have off := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right bits (Nat.le_of_lt i.isLt)) size
  exact ⟨fieldBound allowed fit i,
    (fieldEq allowed off _).trans (readField allowed fit xs i)⟩

#print axioms shifts
#print axioms windowBound
#print axioms readFieldEq
end LatticePost.Reference.CSource
