import WriterSource
import PutField

/-! Interpret the extracted stores as byte read/modify/write operations.
    Addresses are relative to a caller-supplied base. -/
namespace LatticePost.Reference.CSource.Writer
open CValue Bits

abbrev Memory := Nat → Fin 256

def store (base : Nat) (a : Memory) (op : Nat × Nat) : Memory :=
  fun k => if k = base + op.1 then Fin.ofNat 256 ((a k).val ||| op.2) else a k

def run (base i bits v : Nat) (a : Memory) : Memory :=
  (plan i bits v).foldl (store base) a

def addresses (i bits v : Nat) := (plan i bits v).map Prod.fst

theorem bounds {bits : Nat} (ok : supported bits) (i v : Nat) :
    bits < 32 ∧ 1 <<< bits < 2^32 ∧ i*bits &&& 7 < 32 ∧
    ((v &&& (2^bits-1)) <<< (i*bits &&& 7)) < 2^32 := by
  have lt : bits < 32 := by
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have sum := (widthBound ok i).2
  rw [Nat.one_shiftLeft,skipEq,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftLeft_eq]
  refine ⟨lt,Nat.pow_lt_pow_right (by decide) lt,by omega,?_⟩
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.two_pow_pos _))
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem planEq {bits i : Nat} (ok : supported bits) (fit : i*bits < 2^32) (v : Nat) :
    plan i bits v =
    let off := i*bits
    let skip := off &&& 7
    let x := (v &&& (2^bits-1)) <<< skip
    [(off/8,x%256)] ++
      (if skip+bits > 8 then [(off/8+1,(x >>> 8)%256)] else []) ++
      (if skip+bits > 16 then [(off/8+2,(x >>> 16)%256)] else []) := by
  have sum := (widthBound ok i).2
  have add : add32 (i*bits &&& 7) bits = (i*bits &&& 7)+bits := by
    rw [add32,skipEq,Nat.mod_eq_of_lt (by omega)]
  have mask : sub32 (1 <<< bits) 1 = 2^bits-1 := by
    rw [subExact (bounds ok i v).2.1 (by rw [Nat.one_shiftLeft]; exact Nat.two_pow_pos _),
      Nat.one_shiftLeft]
  simp only [plan,show mul32 i bits = i*bits from Nat.mod_eq_of_lt fit,add,mask,
    Nat.add_zero,decide_eq_true_eq]

theorem ordered (i bits v w : Nat) : addresses i bits v = addresses i bits w := by
  simp only [addresses,plan,List.map_append,List.map_cons,List.map_nil]
  split <;> split <;> rfl

theorem footprint {bits i : Nat} (ok : supported bits) (fit : i*bits < 2^32)
    (v j : Nat) : j ∈ addresses i bits v ↔ touches (i*bits) bits j := by
  rw [addresses,planEq ok fit]
  simp only [touches,skipEq]
  split <;> split <;> simp_all <;> omega

theorem storeVal (base p x j : Nat) (a : Memory) :
    (store base a (p,x%256) (base+j)).val =
    if j = p then (a (base+j)).val ||| (x%256) else (a (base+j)).val := by
  have small : (a (base+j)).val ||| (x%256) < 2^8 :=
    Nat.or_lt_two_pow (a (base+j)).isLt (Nat.mod_lt _ (by decide))
  simp only [store,Nat.add_left_cancel_iff]
  split
  · exact Nat.mod_eq_of_lt small
  · rfl

theorem runEq {bits i : Nat} (ok : supported bits) (fit : i*bits < 2^32)
    (v base j : Nat) (a : Memory) :
    (run base i bits v a (base+j)).val =
      (a (base+j)).val ||| piece (i*bits) bits v j := by
  rw [run,planEq ok fit]
  dsimp only [piece]
  split <;> split <;>
    simp only [List.append_nil,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil,
      storeVal] <;>
    repeat' first | rfl | omega | split | rw [Nat.or_zero]

theorem shared {bits i : Nat} (ok : supported bits) (fit : i*bits < 2^32)
    (v base j t : Nat) (a : Memory)
    (outside : 8*j+t < i*bits ∨ i*bits+bits ≤ 8*j+t) :
    (run base i bits v a (base+j)).val.testBit t = (a (base+j)).val.testBit t := by
  rw [runEq ok fit,pieceEq _ _ _ _ (widthBound ok i).2,Nat.testBit_or,byteBit,
    Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow]
  rcases outside with h|h
  · simp [show ¬t+8*j ≥ i*bits by omega]
  · simp [show ¬t+8*j-i*bits < bits by omega]

theorem unchanged {base k : Nat} (ops : List (Nat × Nat)) (a : Memory)
    (miss : ∀ j ∈ ops.map Prod.fst, k ≠ base+j) :
    ops.foldl (store base) a k = a k := by
  induction ops generalizing a with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons,List.forall_mem_cons] at miss
    rw [List.foldl_cons,ih _ miss.2,store,if_neg miss.1]

theorem within {bits i : Nat} (ok : supported bits) (fit : i*bits < 2^32)
    (v base j t : Nat) (a : Memory) (byte : t < 8)
    (inside : i*bits ≤ 8*j+t ∧ 8*j+t < i*bits+bits) :
    (run base i bits v a (base+j)).val.testBit t =
      ((a (base+j)).val.testBit t || v.testBit (8*j+t-i*bits)) := by
  rw [runEq ok fit,pieceEq _ _ _ _ (widthBound ok i).2,Nat.testBit_or,byteBit,
    Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,Nat.add_comm t]
  simp [byte,inside.1,show 8*j+t-i*bits < bits by omega]

#print axioms bounds
#print axioms within
#print axioms unchanged
#print axioms ordered
#print axioms footprint
#print axioms runEq
#print axioms shared
end LatticePost.Reference.CSource.Writer
