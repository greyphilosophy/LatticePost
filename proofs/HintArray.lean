import HintModes

/-! Finite executable version for direct comparison to finish_trial.
    Preserve the full schedule and every intermediate byte assignment. -/
namespace LatticePost.Reference.CSource.HintLoop
open Recovery (Mode layout)
open Candidate (Vector)
open Writer (Memory Buffer represents)

structure ArrayResult where
  weight : Nat
  bad : Bool
  data : Buffer

def arrayStep (p : Layout) (i : Nat) (bit : Bool) (s : ArrayResult) : ArrayResult :=
  let mem := (ops p i s.weight bit p.cap).foldl (Writer.modify 0) s.data
  let w := advance s.weight bit.toNat
  let e := endpoint p.start p.cap i w
  ⟨w,s.bad || excess w p.cap, mem.modify e.1 (fun _ => Fin.ofNat 256 e.2)⟩

def arrayRun (p : Layout) (h : Wire.Sparse.Bits p.rows) (buf : Buffer) : Nat → ArrayResult
  | 0 => ⟨0,false,buf⟩
  | i+1 => arrayStep p i (Wire.Sparse.marked h i) (arrayRun p h buf i)

structure Same (x : ArrayResult) (y : Result) (len : Nat) : Prop where
  weight : x.weight = y.weight
  bad : x.bad = y.bad
  size : x.data.size = len
  memory : represents x.data y.data

theorem arrayRunEq (p : Layout) (h : Wire.Sparse.Bits p.rows) (buf : Buffer)
    (a : Memory) (rep : represents buf a) (n : Nat) :
    Same (arrayRun p h buf n) (run p h a n) buf.size := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rep⟩
  | succ i ih =>
    have updates := Writer.updates 0 (ops p i (run p h a i).weight
      (Wire.Sparse.marked h i) p.cap) _ _ ih.memory
    rw [arrayRun,run]
    simp only [arrayStep,step,ih.weight,ih.bad]
    refine ⟨rfl,rfl,?_,?_⟩
    · rw [Array.size_modify,updates.1,ih.size]
    · intro k lt
      rw [Array.size_modify] at lt
      rw [Array.getElem?_modify,updates.2 _ lt]
      dsimp only
      split
      · rename_i eq
        rw [if_pos eq.symm]
        rfl
      · rename_i ne
        rw [if_neg (Ne.symm ne)]
        rfl

def fast (m : Mode) (w : Nat) (lo z : Vector m) (r v : Residual m) :=
  let p := params m
  let blank : Buffer := Array.replicate (p.start+(p.cap+p.rows)) 0
  let initial := Writer.writeArray 0 (layout m).bits (fun i => Candidate.field m (z i)) 0 blank
  let s := arrayRun p (markedBits m r v) initial (p.rows*256)
  let ok := (responsesOK m w lo z && residualsOK m r v) && !s.bad
  (ok,s.data.toList.map (Candidate.masked ok))

theorem region {buf : Buffer} {a : Memory} (rep : represents buf a)
    (base len : Nat) (fit : base+len ≤ buf.size) :
    List.ofFn (Writer.slice base len a) = (buf.toList.drop base).take len := by
  apply List.ext_getElem
  · simp; omega
  intro j hj h
  simp only [List.getElem_ofFn,Writer.slice,List.getElem_take,List.getElem_drop,Array.getElem_toList]
  rw [List.length_ofFn] at hj
  exact ((Array.getElem?_eq_some_iff.mp (rep (base+j) (by omega))).choose_spec).symm

theorem combined (p : Layout) {buf : Buffer} {s : Result}
    (size : buf.size = p.start+(p.cap+p.rows)) (rep : represents buf s.data) :
    List.ofFn (Writer.slice 0 p.start s.data) ++ bytes p s = buf.toList := by
  rw [bytes,region rep _ _ (by omega),region rep _ _ (by omega),region rep _ _ (by omega)]
  have rest : (buf.toList.drop (p.start+p.cap)).take p.rows =
      buf.toList.drop (p.start+p.cap) := List.take_of_length_le (by simp [size]; omega)
  rw [rest,← List.drop_drop,List.take_append_drop,List.drop_zero,List.take_append_drop]

theorem fastEq (m : Mode) (w : Nat) (lo z : Vector m) (r v : Residual m) :
    fast m w lo z r v = finish m w lo z r v := by
  let p := params m
  let blank : Buffer := Array.replicate (p.start+(p.cap+p.rows)) 0
  have zero : represents blank (fun _ => 0) := by
    intro k lt
    rw [Array.getElem?_eq_getElem lt,Array.getElem_replicate]
  have before := Writer.writeArrayEq 0 (layout m).bits 0
    (fun i => Candidate.field m (z i)) blank _ zero
  have after := arrayRunEq p (markedBits m r v) _ _ before.2 (p.rows*256)
  have allBytes := combined p (after.size.trans (before.1.trans (Array.size_replicate ..))) after.memory
  unfold fast finish output startBuffer
  dsimp only
  rw [after.bad,allBytes]

#print axioms arrayRunEq
#print axioms fastEq
end LatticePost.Reference.CSource.HintLoop
