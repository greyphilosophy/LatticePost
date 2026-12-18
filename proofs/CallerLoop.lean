import CallerSource
import CandidateTrace

/-! The two counters of lp_sign decrease together before each draw.
    Use separate counters here and compare with the finite signer,
    which has just one fuel argument. -/
namespace LatticePost.Reference.CSource.Caller
open Recovery (Buffer Mode zeros layout)
open Signer (Event Result)
set_option maxHeartbeats 800000

structure Receipt where
  used : Nat
  left : Nat
  status : Int
  output : Option Buffer

def finish (left : Nat) (code : Int) (out : Buffer) : Receipt :=
  ⟨0,if Source.retire code then 0 else left,code,some out⟩

def charge (r : Receipt) := { r with used := r.used+1 }

def loop (t : Nat → Event Buffer) (size : Nat) : Nat → Nat → Nat → Receipt
  | _,left,0 => finish left (-1) (zeros size)
  | start,left,n+1 =>
    if Source.active (n+1) left then
      let remaining := left-1
      charge (match t start with
        | none => finish remaining (-2) (zeros size)
        | some none => loop t size (start+1) remaining n
        | some (some sig) => finish remaining 1 sig)
    else finish left (-1) (zeros size)

def code : Signer.Status Buffer → Int
  | .invalid => 0
  | .error => -2
  | .exhausted => -1
  | .sent _ => 1

def observe (writable : Bool) (size left : Nat) (r : Result Buffer) : Receipt :=
  ⟨r.used,Signer.after left r,code r.status,
    if writable then some (Signer.output (zeros size) r) else none⟩

theorem bump (size left : Nat) (r : Result Buffer) :
    charge (observe true size left r) = observe true size (left+1) (Signer.bump r) := by
  obtain ⟨n,s⟩ := r
  cases s <;> simp [charge,observe,Signer.bump,Signer.after,Signer.output]

theorem loopEq (t : Nat → Event Buffer) (size start left cap : Nat) :
    loop t size start left cap =
      observe true size left (Signer.run t start (min cap left)) := by
  induction cap generalizing start left with
  | zero => rw [loop,Nat.zero_min,Signer.run]; rfl
  | succ n ih =>
    cases left with
    | zero => rw [loop,Nat.min_zero,Signer.run]; rfl
    | succ j =>
      rw [loop,Nat.succ_min_succ,Signer.run]
      have active : Source.active (n+1) (j+1) = true := by simp [Source.active]
      simp only [active,if_true,Nat.add_sub_cancel]
      cases t start with
      | none => rfl
      | some x =>
        cases x with
        | none => exact (congrArg charge (ih (start+1) j)).trans (bump size j _)
        | some sig => rfl

structure Input where
  writable : Bool
  hasKey : Bool
  hasMessage : Bool
  size : Nat
  len : Nat
  tag : Stream.Byte
  allocated : Bool
  encoded : Bool
  hashed : Bool

def valid (m : Mode) (x : Input) :=
  x.writable && x.hasKey && x.hasMessage &&
    decide (x.size = (layout m).signatureBytes) && decide (x.len ≠ 0) &&
    decide (x.len = Recovery.size m x.tag.val)

def prepared (x : Input) := x.allocated && x.encoded && x.hashed

def execute (m : Mode) (x : Input) (t : Nat → Event Buffer) (start left cap : Nat) : Receipt :=
  if Source.nullOutput x.writable then ⟨0,left,0,none⟩
  else
    let out := zeros x.size
    if Source.invalid x.hasKey x.hasMessage x.size (layout m).signatureBytes x.len
        (Recovery.size m x.tag.val) then ⟨0,left,0,some out⟩
    else if Source.empty cap left then ⟨0,left,-1,some out⟩
    else if Source.unavailable x.allocated then finish left (-2) out
    else if Source.failed x.encoded x.hashed then finish left (-2) out
    else loop t x.size start left cap

theorem refinement (m : Mode) (x : Input) (t : Nat → Event Buffer) (start left cap : Nat) :
    execute m x t start left cap =
    observe x.writable x.size left (Signer.call (valid m x) (prepared x) t start left cap) := by
  have bad : Source.invalid x.hasKey x.hasMessage x.size (layout m).signatureBytes x.len
      (Recovery.size m x.tag.val) =
      !(x.hasKey && x.hasMessage && decide (x.size = (layout m).signatureBytes) &&
        decide (x.len ≠ 0) && decide (x.len = Recovery.size m x.tag.val)) := by
    simp [Source.invalid]
  have noneLeft : Source.empty cap left = true ↔ cap = 0 ∨ left = 0 := by simp [Source.empty]
  unfold execute
  rw [bad]
  cases out : x.writable with
  | false => simp [Source.nullOutput,valid,Signer.call,observe,Signer.after,code,out]
  | true =>
    simp only [Source.nullOutput,Bool.not_true,Bool.false_eq_true,if_false,Signer.call,valid,
      out,Bool.true_and,noneLeft]
    split
    · rfl
    split
    · rfl
    cases alloc : x.allocated <;> cases enc : x.encoded <;> cases hash : x.hashed <;>
      simp [prepared,alloc,enc,hash,Source.unavailable,Source.failed,loopEq] <;> rfl

#print axioms loopEq
#print axioms refinement
end LatticePost.Reference.CSource.Caller
