import RefinePacking
import WriterArray

/-! Executable event log for full-size public packing comparisons.
    Array evaluation and logical memory give the same old and new bytes. -/
namespace LatticePost.Reference.CSource.Refine
open Typed
set_option maxHeartbeats 1600000

def arrayLog (p : Addr) (bits : Nat) : List Nat → Nat → Writer.Buffer → Log
  | [],_,_ => []
  | x::xs,i,buf =>
    let ops := Writer.plan i bits x
    changes p (fun j => buf[j]?.getD 0) ops ++
      arrayLog p bits xs (i+1) (ops.foldl (Writer.modify 0) buf)

theorem arrayLogEq (p : Addr) {bits i n : Nat} (xs : Fin n → Nat)
    (buf : Writer.Buffer) (a : Writer.Memory) (rep : Writer.represents buf a)
    (ok : Bits.supported bits) (fit : (i+n)*bits ≤ 8*buf.size) (small : 8*buf.size < 2^32) :
    arrayLog p bits (List.ofFn xs) i buf = packing p bits xs i a := by
  induction n generalizing i a buf with
  | zero => rfl
  | succ n ih =>
    have same := Writer.updates 0 (Writer.plan i bits (xs 0)) buf a rep
    have bound := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right bits (Nat.le_add_right i (n+1)))
      (Nat.lt_of_le_of_lt fit small)
    rw [List.ofFn_succ,arrayLog,packing]
    refine congr (congrArg List.append (changesExt ?_))
      (ih _ _ _ same.2 (by rwa [same.1,Nat.add_right_comm,Nat.add_assoc]) (by rwa [same.1]))
    intro j mem
    have hit := (Writer.footprint ok bound (xs 0) j).mp mem
    let idx : Fin (i+(n+1)) := ⟨i,by omega⟩
    have lt := Bits.fieldBound ok fit idx j hit
    rw [rep _ lt]
    rfl

#print axioms arrayLogEq
end LatticePost.Reference.CSource.Refine
