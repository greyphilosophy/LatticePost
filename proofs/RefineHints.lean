import RefineTheorems
import HintAccess
import HintSuffix

/-! Typed updates to the sparse hint bytes. Every slot executes a read
    and an OR-store. Each coefficient also overwrites the current row
    endpoint, including temporary values on rejected attempts. -/
namespace LatticePost.Reference.CSource.Refine
open Typed
open Stream (Byte)
open HintLoop (Layout)
open Wire.Sparse (marked)
set_option maxHeartbeats 1600000

def suffixSize (p : Layout) := p.start + (p.cap + p.rows)

def hintStep (p : Layout) (q : Addr) (i : Nat) (bit : Bool) (s : HintLoop.Result) : Log :=
  let slots := HintLoop.ops p i s.weight bit p.cap
  let w := HintLoop.advance s.weight bit.toNat
  let e := HintLoop.endpoint p.start p.cap i w
  changes q s.data slots ++ [.store (shift q e.1) (Fin.ofNat 256 e.2)]

def hintOps (p : Layout) (q : Addr) (h : Wire.Sparse.Bits p.rows) (mem : Writer.Memory) : Nat → Log
  | 0 => []
  | i+1 => hintOps p q h mem i ++ hintStep p q i (marked h i) (HintLoop.run p h mem i)

variable {p : Layout} {q : Addr} {t : Alloc} {a u : Chunk}

theorem lineAssign (a : Chunk) (q : Addr) (j : Nat) (v : Byte) :
    line (write a (shift q j) [v]) q = fun k => if k = j then v else line a q k := by
  funext k
  by_cases eq : k = j
  · subst k
    simp only [if_true,line,byte,atStore,Int.toNat_natCast]
    exact Fin.ext (Nat.mod_eq_of_lt v.isLt)
  · have same := frameIff.mp (singleFrame a (shift q j) v) (shift q k)
      (by simp only [separated,shift]; omega)
    simp only [line,byte,same,if_neg eq]

theorem hintStepSafe (u : Chunk) (valid : p.valid) (typed : is_uint8_chunk a)
    (live : valid_rw t q (suffixSize p)) {i : Nat} (lt : i < p.rows*256)
    (bit : Bool) (s : HintLoop.Result) (same : line a q = s.data) :
    let ops := hintStep p q i bit s
    let last := replay u a ops
    Safe t u a ops ∧ Frame a last q (suffixSize p) ∧
      line last q = (HintLoop.step p i bit s).data := by
  let slots := HintLoop.ops p i s.weight bit p.cap
  let w := HintLoop.advance s.weight bit.toNat
  let e := HintLoop.endpoint p.start p.cap i w
  have fits : e.1 + 1 ≤ suffixSize p := by
    simp only [e,HintLoop.endEq valid lt,suffixSize]
    omega
  have ok : ∀ j ∈ slots.map Prod.fst, 0 ≤ j ∧ j < 0 + suffixSize p := by
    unfold slots
    rw [HintLoop.order valid]
    intro j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    have := List.mem_range.mp hk
    unfold suffixSize
    omega
  have first := changesSafe (p := q) u typed (by simpa using live) slots ok
  simp only [Int.natCast_zero,shiftZero,same] at first
  obtain ⟨safe,fr,mem⟩ := first
  have dst := (subrange live _ _ fits).2.1
  simp only [hintStep,safeAppend,replayAppend]
  refine ⟨⟨safe,dst,trivial⟩,transFrame fr (subFrame (singleFrame _ _ _) fits),?_⟩
  exact (lineAssign _ q e.1 (Fin.ofNat 256 e.2)).trans
    (congrArg (fun f : Writer.Memory => fun k => if k = e.1 then Fin.ofNat 256 e.2 else f k) mem)

theorem hintsSafe (valid : p.valid) (typed : is_uint8_chunk a) (clean : is_uint8_chunk u)
    (live : valid_rw t q (suffixSize p)) (h : Wire.Sparse.Bits p.rows) (n : Nat)
    (bound : n ≤ p.rows*256) :
    let ops := hintOps p q h (line a q) n
    let last := replay u a ops
    Safe t u a ops ∧ Frame a last q (suffixSize p) ∧
      line last q = (HintLoop.run p h (line a q) n).data := by
  induction n with
  | zero => exact ⟨trivial,reflFrame _ _ _,rfl⟩
  | succ i ih =>
    obtain ⟨safe,fr,mem⟩ := ih (by omega)
    obtain ⟨ok,post,eq⟩ := hintStepSafe u valid (replayTyped clean typed _) live
      (i := i) bound (marked h i) _ mem
    simp only [hintOps,replayAppend,safeAppend,HintLoop.run]
    exact ⟨⟨safe,ok⟩,transFrame fr post,eq⟩

#print axioms hintStepSafe
#print axioms hintsSafe
end LatticePost.Reference.CSource.Refine
