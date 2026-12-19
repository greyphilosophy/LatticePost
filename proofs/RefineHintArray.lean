import RefinePaired
import RefineArray
import HintArray

/-! Preserve the full intermediate log when evaluating the sparse hint
    loop on finite arrays. Retain rejected rows and wrapped counts. -/
namespace LatticePost.Reference.CSource.Refine
open Typed
open HintLoop (Layout ArrayResult)
open Wire.Sparse (marked)
set_option maxHeartbeats 1800000

def slotLog (q : Addr) : Writer.Buffer → List (Nat × Nat) → Log
  | _,[] => []
  | buf,x::xs =>
    let old := buf[x.1]?.getD 0
    let value := Fin.ofNat 256 (old.val ||| x.2)
    pair (shift q x.1) old value ++ slotLog q (Writer.modify 0 buf x) xs

theorem slotLogEq (q : Addr) (buf : Writer.Buffer) (a : Writer.Memory) (ops : List (Nat × Nat))
    (rep : Writer.represents buf a) (fit : ∀ j ∈ ops.map Prod.fst, j < buf.size) :
    slotLog q buf ops = changes q a ops := by
  induction ops generalizing buf a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.forall_mem_cons] at fit
    have valid : Writer.represents (Writer.modify 0 buf x) (Writer.store 0 a x) :=
      (Writer.updates 0 [x] buf a rep).2
    have size : (Writer.modify 0 buf x).size = buf.size := Array.size_modify
    rw [changes,slotLog,ih _ _ valid (by rw [size]; exact fit.2)]
    simp only [rep _ fit.1,Option.getD_some,Writer.store,Nat.zero_add,if_true]

def arrayVisit (p : Layout) (q : Addr) (i : Nat) (bit : Bool) (s : ArrayResult) :=
  let slots := HintLoop.ops p i s.weight bit p.cap
  let w := HintLoop.advance s.weight bit.toNat
  let e := HintLoop.endpoint p.start p.cap i w
  slotLog q s.data slots ++ [.store (shift q e.1) (Fin.ofNat 256 e.2)]

def history (p : Layout) (q : Addr) (h : Wire.Sparse.Bits p.rows) (buf : Writer.Buffer) :
    Nat → ArrayResult × List Log
  | 0 => (⟨0,false,buf⟩,[])
  | i+1 =>
    let prev := history p q h buf i
    let bit := marked h i
    (HintLoop.arrayStep p i bit prev.1,arrayVisit p q i bit prev.1 :: prev.2)

variable {p : Layout} {q : Addr} {buf : Writer.Buffer} {a : Writer.Memory}

theorem historyEq (q : Addr) (valid : p.valid) (h : Wire.Sparse.Bits p.rows)
    (size : buf.size = suffixSize p) (rep : Writer.represents buf a) (n : Nat) :
    let r := history p q h buf n
    r.1 = HintLoop.arrayRun p h buf n ∧ r.2.reverse.flatten = hintOps p q h a n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    have state := HintLoop.arrayRunEq p h buf a rep i
    let slots := HintLoop.ops p i (HintLoop.run p h a i).weight (marked h i) p.cap
    have fit : ∀ j ∈ slots.map Prod.fst, j < (HintLoop.arrayRun p h buf i).data.size := by
      unfold slots
      rw [HintLoop.order valid,state.size,size]
      intro j hj
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
      have := List.mem_range.mp hk
      unfold suffixSize
      omega
    have eq := slotLogEq q _ _ slots state.memory fit
    unfold slots at eq
    simp only [history,ih.1,HintLoop.arrayRun,List.reverse_cons,List.flatten_append,
      List.flatten_cons,List.flatten_nil,List.append_nil,ih.2,hintOps,arrayVisit,hintStep,
      state.weight,eq,and_self]

def arrayTail (p : Layout) (q : Addr) (h : Wire.Sparse.Bits p.rows) (buf : Writer.Buffer)
    (other : Bool) :=
  let r := history p q h buf (p.rows*256)
  r.2.reverse.flatten ++ maskOps (other && !r.1.bad) q r.1.data.toList

theorem arrayTailEq (valid : p.valid) (h : Wire.Sparse.Bits p.rows) (other : Bool)
    (size : buf.size = suffixSize p) {mem : Chunk} (rep : Writer.represents buf (line mem q)) :
    arrayTail p q h buf other = tailBytes p q h mem other := by
  have hist := historyEq q valid h size rep (p.rows*256)
  have state := HintLoop.arrayRunEq p h buf _ rep (p.rows*256)
  have all := HintLoop.combined p (state.size.trans size) state.memory
  simp only [arrayTail,tailBytes,hist.1,hist.2,state.bad,all]

#print axioms slotLogEq
#print axioms historyEq
#print axioms arrayTailEq
end LatticePost.Reference.CSource.Refine
