import RadixIndex

/-! Little-endian field reads, with the exact conditional byte loads.
    Byte positions outside a buffer are irrelevant by accessBound. -/
namespace LatticePost.Reference.Bits
open Wire (value emit emitRead)
open Seeded (Bytes)

def byteAt (x j : Nat) := x / 2^(8*j) % 2^8

theorem byteAtEq {n : Nat} (a : Bytes n) (j : Fin n) :
    byteAt (value a) j.val = (a j).val := by
  have eq := congrArg Fin.val (congrFun (emitRead (by decide : 0 < 256) a) j)
  rw [byteAt,Nat.pow_mul]
  exact eq

theorem byteBit (x j k : Nat) : (byteAt x j).testBit k =
    (decide (k < 8) && x.testBit (k + 8*j)) := by
  rw [byteAt,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]

def window (read : Nat → Nat) (j len : Nat) :=
  let a := read j
  let b := if len > 8 then a ||| (read (j+1) <<< 8) else a
  if len > 16 then b ||| (read (j+2) <<< 16) else b

def field (read : Nat → Nat) (off bits : Nat) :=
  let skip := off &&& 7
  (window read (off/8) (skip+bits) >>> skip) &&& (2^bits-1)

theorem skipEq (off : Nat) : off &&& 7 = off%8 :=
  Nat.and_two_pow_sub_one_eq_mod off 3

theorem windowBit (x j len k : Nat) (ok : k < len) (le : len ≤ 24) :
    (window (byteAt x) j len).testBit k = x.testBit (k + 8*j) := by
  have b : (if len > 8 then byteAt x j ||| (byteAt x (j+1) <<< 8)
      else byteAt x j).testBit k =
      (decide (k < 16) && x.testBit (k + 8*j)) := by
    by_cases more : len > 8
    · rw [if_pos more,Nat.testBit_or,Nat.testBit_shiftLeft,byteBit,byteBit]
      by_cases first : k < 8
      · simp [first,show ¬k ≥ 8 by omega,show k < 16 by omega]
      · simp [first,show k ≥ 8 by omega,show k-8+8*(j+1) = k+8*j by omega,
          show k-8 < 8 ↔ k < 16 by omega]
    · rw [if_neg more,byteBit]
      simp [show k < 8 by omega,show k < 16 by omega]
  dsimp only [window]
  by_cases more : len > 16
  · rw [if_pos more,Nat.testBit_or,b,Nat.testBit_shiftLeft,byteBit]
    by_cases first : k < 16
    · simp [first,show ¬k ≥ 16 by omega]
    · simp [first,show k ≥ 16 by omega,show k-16 < 8 by omega,
        show k-16+8*(j+2) = k+8*j by omega]
  · rw [if_neg more,b]
    simp [show k < 16 by omega]

theorem fieldEq (x off bits : Nat) (le : off%8+bits ≤ 24) :
    field (byteAt x) off bits = x / 2^off % 2^bits := by
  dsimp only [field]
  rw [skipEq,Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
    Nat.testBit_shiftRight]
  by_cases good : k < bits
  · rw [windowBit _ _ _ _ (by omega) le,show off%8+k+8*(off/8) = k+off by omega]
  · simp [good]

def touches (off bits j : Nat) : Prop :=
  j = off/8 ∨ (off%8+bits > 8 ∧ j = off/8+1) ∨ (off%8+bits > 16 ∧ j = off/8+2)

theorem accessBound {off bits j b : Nat} (pos : 0 < bits) (fit : off+bits ≤ 8*b)
    (t : touches off bits j) : j < b := by
  unfold touches at t
  omega

theorem windowEq {f g : Nat → Nat} {off bits : Nat}
    (same : ∀ j, touches off bits j → f j = g j) :
    field f off bits = field g off bits := by
  dsimp only [field,window]
  rw [skipEq, same (off/8) (Or.inl rfl)]
  by_cases two : off%8+bits > 8
  · rw [if_pos two,if_pos two,same (off/8+1) (Or.inr (Or.inl ⟨two,rfl⟩))]
    by_cases three : off%8+bits > 16
    · rw [if_pos three,if_pos three,same (off/8+2) (Or.inr (Or.inr ⟨three,rfl⟩))]
    · rw [if_neg three,if_neg three]
  · have three : ¬off%8+bits > 16 := by omega
    rw [if_neg three,if_neg three,if_neg two,if_neg two]

def supported (bits : Nat) :=
  bits = 3 ∨ bits = 4 ∨ bits = 6 ∨ bits = 10 ∨ bits = 13 ∨ bits = 18 ∨ bits = 20

theorem widthBound {bits : Nat} (allowed : supported bits) (i : Nat) :
    0 < bits ∧ i*bits%8+bits ≤ 24 := by
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem fieldBound {bits n b : Nat} (allowed : supported bits) (fit : n*bits ≤ 8*b)
    (i : Fin n) : ∀ j, touches (i.val*bits) bits j → j < b := by
  intro j t
  have e := Nat.mul_le_mul_right bits i.isLt
  rw [Nat.succ_mul] at e
  exact accessBound (widthBound allowed i.val).1 (Nat.le_trans e fit) t

def read {b : Nat} (xs : Bytes b) (j : Nat) := if lt : j < b then (xs ⟨j,lt⟩).val else 0

theorem readField {bits n b : Nat} (allowed : supported bits) (fit : n*bits ≤ 8*b)
    (xs : Bytes b) (i : Fin n) :
    field (read xs) (i.val*bits) bits =
      (emit (2^bits) (Nat.two_pow_pos _) n (value xs) i).val := by
  have same : ∀ j, touches (i.val*bits) bits j → read xs j = byteAt (value xs) j := by
    intro j t
    have lt := fieldBound allowed fit i j t
    rw [read,dif_pos lt]
    exact (byteAtEq xs ⟨j,lt⟩).symm
  rw [windowEq same,fieldEq _ _ _ (widthBound allowed i.val).2,
    Nat.mul_comm i.val bits,Nat.pow_mul]
  rfl

#print axioms windowBit
#print axioms widthBound
#print axioms fieldBound
#print axioms readField
end LatticePost.Reference.Bits
