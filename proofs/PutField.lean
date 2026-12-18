import ReadField

/-! OR a masked field into one, two or three bytes. Accumulated writes
    to shared bytes retain the earlier bits. -/
namespace LatticePost.Reference.Bits
open PointMass (Tuple)
open Wire (value octets)

def piece (off bits v j : Nat) :=
  let skip := off &&& 7
  let x := (v &&& (2^bits-1)) <<< skip
  if j = off/8 then x%256
  else if skip+bits > 8 ∧ j = off/8+1 then (x >>> 8)%256
  else if skip+bits > 16 ∧ j = off/8+2 then (x >>> 16)%256
  else 0

theorem byteOfShift (x off j : Nat) (ge : off/8 ≤ j) :
    byteAt (x <<< off) j = byteAt (x <<< (off%8)) (j-off/8) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [byteBit,byteBit,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
      show (k + 8*j ≥ off) ↔ (k + 8*(j-off/8) ≥ off%8) by omega,
      show k + 8*j-off = k + 8*(j-off/8)-off%8 by omega]

theorem outside (off bits x j : Nat) (le : off%8+bits ≤ 24) (small : x < 2^bits)
    (miss : ¬touches off bits j) : byteAt (x <<< off) j = 0 := by
  unfold touches at miss
  apply Nat.eq_of_testBit_eq
  intro k
  rw [byteBit,Nat.testBit_shiftLeft]
  by_cases kept : k < 8 ∧ k+8*j ≥ off
  · have over : bits ≤ k+8*j-off := by omega
    have no := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
      (Nat.pow_le_pow_right (by decide) over))
    simp [no]
  · by_cases eight : k < 8
    · simp [show ¬k+8*j ≥ off by omega]
    · simp [eight]

theorem pieceEq (off bits v j : Nat) (le : off%8+bits ≤ 24) :
    piece off bits v j = byteAt ((v % 2^bits) <<< off) j := by
  dsimp only [piece]
  rw [skipEq,Nat.and_two_pow_sub_one_eq_mod]
  split
  · rename_i eq
    rw [byteOfShift _ _ _ (by omega),eq,Nat.sub_self,byteAt,Nat.mul_zero,Nat.pow_zero,
        Nat.div_one]
  · rename_i ne
    split
    · rename_i two
      rw [byteOfShift _ _ _ (by omega),show j-off/8 = 1 by omega,byteAt,
        Nat.shiftRight_eq_div_pow]
    · rename_i nt
      split
      · rename_i three
        rw [byteOfShift _ _ _ (by omega),show j-off/8 = 2 by omega,byteAt,
          Nat.shiftRight_eq_div_pow]
      · rename_i nh
        exact (outside _ _ _ _ le (Nat.mod_lt _ (Nat.two_pow_pos _))
          (fun h => h.elim ne (fun t => t.elim nt nh))).symm

theorem orByte (x y j : Nat) : byteAt (x ||| y) j = byteAt x j ||| byteAt y j := by
  rw [byteAt,byteAt,byteAt,Nat.or_div_two_pow,Nat.or_mod_two_pow]

theorem join {bits : Nat} (x : Fin (2^bits)) (xs : Nat) :
    x.val + 2^bits*xs = x.val ||| (xs <<< bits) := by
  rw [Nat.add_comm,Nat.two_pow_add_eq_or_of_lt x.isLt,Nat.or_comm,Nat.shiftLeft_eq,
    Nat.mul_comm]

def write {bits : Nat} : {n : Nat} → Tuple n (2^bits) → Nat → (Nat → Nat) → Nat → Nat
  | 0, _, _, buf => buf
  | _+1, xs, off, buf =>
    write (Radix.tail xs) (off+bits) (fun j => buf j ||| piece off bits (xs 0).val j)

theorem writeEq {bits n : Nat} (allowed : supported bits) (xs : Tuple n (2^bits))
    (i : Nat) (buf : Nat → Nat) (j : Nat) :
    write xs (i*bits) buf j = buf j ||| byteAt (value xs <<< (i*bits)) j := by
  induction n generalizing i buf with
  | zero => simp [write,value,byteAt]
  | succ n ih =>
    rw [write,← Nat.succ_mul,ih,pieceEq _ _ _ _ (widthBound allowed i).2,
      Nat.mod_eq_of_lt (xs 0).isLt,Nat.or_assoc,← orByte]
    change _ = buf j ||| byteAt (((xs 0).val + 2^bits*value (Radix.tail xs)) <<< (i*bits)) j
    rw [join,Nat.shiftLeft_or_distrib,← Nat.shiftLeft_add,Nat.succ_mul,Nat.add_comm bits]

theorem writePack {bits n : Nat} (allowed : supported bits)
    (xs : Tuple n (2^bits)) (b : Nat) (j : Fin b) :
    write xs 0 (fun _ => 0) j.val = (octets b xs j).val := by
  have eq := writeEq allowed xs 0 (fun _ => 0) j.val
  simp only [Nat.zero_mul,Nat.shiftLeft_zero,Nat.zero_or] at eq
  rw [eq,byteAt,Nat.pow_mul]
  rfl

#print axioms pieceEq
#print axioms writeEq
#print axioms writePack
end LatticePost.Reference.Bits
