import RefineRecovery
import MemoryAreas

/-! Interpret the generated put_field plan as individual loads and stores.
    The old byte in a shared cell comes from the immediately preceding heap. -/
namespace LatticePost.Reference.CSource.Refine
open Typed
open Stream (Byte)
set_option maxHeartbeats 1400000

def changes (p : Addr) : Writer.Memory → List (Nat × Nat) → Log
  | _,[] => []
  | mem,x::xs =>
    let after := Writer.store 0 mem x
    pair (shift p x.1) (mem x.1) (after x.1) ++ changes p after xs

variable {a u : Chunk} {p : Addr} {t : Alloc} {i bits off len : Nat}

theorem lineStore (a : Chunk) (p : Addr) (op : Nat × Nat) :
    let v := Writer.store 0 (line a p) op op.1
    line (write a (shift p op.1) [v]) p = Writer.store 0 (line a p) op := by
  intro v
  funext k
  by_cases eq : k = op.1
  · subst k
    change Fin.ofNat 256 ((write a (shift p op.1) [v] (shift p op.1)).toNat) = v
    rw [atStore,Int.toNat_natCast]
    exact Fin.ext (Nat.mod_eq_of_lt v.isLt)
  · have same := frameIff.mp (singleFrame a (shift p op.1) v) (shift p k)
      (by simp only [separated,shift]; omega)
    simp only [line,byte,same,Writer.store,Nat.zero_add,if_neg eq]

theorem changesSafe (u : Chunk) (typed : is_uint8_chunk a)
    (live : valid_rw t (shift p off) len) (ops : List (Nat × Nat))
    (fit : ∀ j ∈ ops.map Prod.fst, off ≤ j ∧ j < off+len) :
    let log := changes p (line a p) ops
    let last := replay u a log
    Safe t u a log ∧ Frame a last (shift p off) len ∧
      line last p = ops.foldl (Writer.store 0) (line a p) := by
  induction ops generalizing a with
  | nil => exact ⟨trivial,reflFrame a _ _,rfl⟩
  | cons op ops ih =>
    simp only [List.map_cons,List.forall_mem_cons] at fit
    obtain ⟨⟨lo,hi⟩,rest⟩ := fit
    let q := shift p op.1
    let v := Writer.store 0 (line a p) op op.1
    let next := write a q [v]
    have first := (subrange live (op.1-off) 1 (by omega)).2
    rw [shiftShift,show (off : Int) + ↑(op.1-off) = op.1 by omega] at first
    have fr : Frame a next (shift p off) len := by
      have step := subFrame (p := shift p off) (n := len) (j := op.1-off)
        (singleFrame a _ v) (by omega)
      rw [shiftShift,show (off : Int) + ↑(op.1-off) = op.1 by omega] at step
      exact step
    have lineEq : line next p = Writer.store 0 (line a p) op := lineStore a p op
    have tail := ih (a := next) (writeTyped typed _ _) rest
    rw [lineEq] at tail
    exact ⟨⟨⟨first.2,(exactByte typed q).symm⟩,first.1,tail.1⟩,
      transFrame fr tail.2.1,tail.2.2⟩

theorem putSafe (u : Chunk) (v : Nat) (ok : Bits.supported bits) (fit : i*bits < 2^32)
    (typed : is_uint8_chunk a) (live : valid_rw t (shift p (start i bits)) (span i bits)) :
    let log := changes p (line a p) (Writer.plan i bits v)
    let last := replay u a log
    Safe t u a log ∧ Put p bits i v a last ∧ line last p = Writer.run 0 i bits v (line a p) := by
  have inside : ∀ j ∈ Writer.addresses i bits v,
      start i bits ≤ j ∧ j < start i bits + span i bits := by
    intro j mem
    have touch := (Writer.footprint ok fit v j).mp mem
    have pos := (Bits.widthBound ok i).1
    simp only [Bits.touches,start,span,Nat.succ_mul] at *
    omega
  obtain ⟨safe,fr,out⟩ := changesSafe u typed live _ inside
  have post := (Writer.postIff (base := 0) (v := v) ok fit).mpr out
  simp only [Writer.post,Nat.zero_add] at post
  exact ⟨safe,⟨fr,post.2⟩,out⟩

#print axioms lineStore
#print axioms changesSafe
#print axioms putSafe
end LatticePost.Reference.CSource.Refine
