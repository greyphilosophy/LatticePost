import HintScan
import ByteJobs

/-! Reassemble the projected slots and endpoints. Model the final
    clearing mask on the entire suffix, including rejected responses. -/
namespace LatticePost.Reference.HintScan
open Wire.Sparse
open Stream (Byte)
open PointMass (digits)
variable {rows : Nat}

def slots (cap : Nat) (h : Bits rows) :=
  List.ofFn fun j : Fin cap => Fin.ofNat 256 ((run cap h (rows*256)).slot j.val)

def bytes (cap : Nat) (h : Bits rows) :=
  slots cap h ++ List.ofFn fun r : Fin rows => (run cap h (rows*256)).stop r.val

theorem padded (cap : Nat) (xs : List Byte) (ok : xs.length ≤ cap) :
    (List.ofFn fun j : Fin cap => Fin.ofNat 256 (atSlot xs j.val)) =
      xs ++ List.replicate (cap-xs.length) 0 := by
  apply List.ext_getElem
  · simp; omega
  intro i h h'
  simp only [List.getElem_ofFn,atSlot]
  by_cases lt : i < xs.length
  · rw [List.getElem_append_left lt,List.getElem?_eq_getElem lt]
    exact Fin.ext (Nat.mod_eq_of_lt xs[i].isLt)
  · rw [List.getElem_append_right (by omega),List.getElem_replicate,
        List.getElem?_eq_none (by omega)]
    rfl

theorem canonical (cap : Nat) (h : Bits rows) (fit : rows*256 ≤ base32)
    (ok : (digits (rows*256)).xs.countP h ≤ cap) :
    bytes cap h = packHint cap h := by
  rw [← weight] at ok
  have slotsEq : slots cap h = pool h rows ++ List.replicate (cap-(pool h rows).length) 0 := by
    simp only [slots,(invariant cap h _ fit).2.2]
    exact padded cap _ ok
  have ends : (fun r : Fin rows => (run cap h (rows*256)).stop r.val) = endpoints h := by
    funext r
    exact lastStop cap h r.val _ (by omega) fit
  rw [bytes,slotsEq,ends,packHint]

def keep (cap : Nat) (h : Bits rows) (other : Bool) :=
  other && !(run cap h (rows*256)).bad

theorem keepIff (cap : Nat) (h : Bits rows) (other : Bool) (fit : rows*256 ≤ base32) :
    keep cap h other = true ↔ other = true ∧ (digits (rows*256)).xs.countP h ≤ cap := by
  rw [keep,(invariant cap h _ fit).2.1,← weight]
  change (other && !decide ((pool h rows).length > cap)) = true ↔ _
  simp

def clear (ok : Bool) (xs : List Byte) :=
  xs.map fun x => Fin.ofNat 256 (x.val &&& ScanBits.mask ok)

theorem clearing (ok : Bool) (xs : List Byte) :
    clear ok xs = if ok then xs else List.replicate xs.length 0 := by
  induction xs with
  | nil => cases ok <;> rfl
  | cons a xs ih =>
    have fit : a.val < base32 := Nat.lt_trans a.isLt (by decide)
    unfold clear at *
    rw [List.map_cons,ScanBits.take fit,ih]
    cases ok
    · simp [List.replicate_succ]
    · simp only [if_true]
      exact congrArg (fun b => b :: xs) (Fin.ext (Nat.mod_eq_of_lt a.isLt))

def suffix (cap : Nat) (h : Bits rows) (other : Bool) (response : List Byte) :=
  clear (keep cap h other) (response ++ bytes cap h)

theorem suffixEq (cap : Nat) (h : Bits rows) (other : Bool) (response : List Byte)
    (fit : rows*256 ≤ base32) :
    suffix cap h other response =
    if other = true ∧ (digits (rows*256)).xs.countP h ≤ cap then
      response ++ packHint cap h
    else List.replicate (response.length+(cap+rows)) 0 := by
  simp only [suffix,clearing,keepIff cap h other fit]
  split
  · rename_i ok
    rw [canonical cap h fit ok.2]
  · simp [bytes,slots]

#print axioms canonical
#print axioms keepIff
#print axioms suffixEq
end LatticePost.Reference.HintScan
