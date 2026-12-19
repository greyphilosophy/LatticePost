import CallerTrace

/-! Workspace allocation, per-retry cleanup and final clear-free calls.
    This observes requests to cleanse buffers, not physical erasure. -/
namespace LatticePost.Reference.CSource.Lifetime.Work
open Recovery (Buffer Mode)
open Signer (Event)
set_option maxHeartbeats 1000000

inductive Op
  | request (allocated : Bool)
  | draw | wipeTrial | wipeHash | close
  deriving DecidableEq, Repr

def retry : List Op := [.draw,.wipeTrial,.wipeHash]

def visits (t : Nat → Event Buffer) : Nat → Nat → List Op
  | _,0 => []
  | j,k+1 =>
    match t j with
    | some none => retry ++ visits t (j+1) k
    | _ => [.draw]

def inside (status : Int) : Nat → List Op
  | 0 => []
  | n+1 =>
    if n = 0 ∧ status ≠ -1 then [.draw]
    else retry ++ inside status n

theorem format (t : Nat → Event Buffer) (start fuel : Nat) :
    let r := Signer.run t start fuel
    visits t start fuel = inside (Caller.code r.status) r.used := by
  induction fuel generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [visits,Signer.run]
    cases first : t start with
    | none => rfl
    | some v =>
      cases v with
      | some x => rfl
      | none =>
        have step := ih (start+1)
        simp only [Signer.bump] at step ⊢
        rw [step,inside]
        have empty : (Signer.run t (start+1) n).used = 0 →
            Caller.code (Signer.run t (start+1) n).status = -1 := by
          cases n with
          | zero => exact fun _ => rfl
          | succ k =>
            rw [Signer.run]
            split <;> simp [Signer.bump]
        rw [if_neg (fun h => h.2 (empty h.1))]

def needed (m : Mode) (x : Caller.Input) (left cap : Nat) :=
  Caller.valid m x && !(Caller.Source.empty cap left)

def calls (m : Mode) (x : Caller.Input) (t : Nat → Event Buffer) (start left cap : Nat) : List Op :=
  if needed m x left cap then
    [.request x.allocated] ++
      (if Caller.prepared x then visits t start (min cap left) else []) ++ [.close]
  else []

theorem callsEq (m : Mode) (x : Caller.Input) (t : Nat → Event Buffer) (start left cap : Nat) :
    let r := Caller.execute m x t start left cap
    calls m x t start left cap =
      if needed m x left cap then
        [.request x.allocated] ++ inside r.status r.used ++ [.close]
      else [] := by
  intro r
  unfold calls
  split
  · rename_i h
    have ⟨good,room⟩ : Caller.valid m x = true ∧ (cap ≠ 0 ∧ left ≠ 0) := by
      simpa [needed,Caller.Source.empty] using h
    unfold r
    rw [Caller.refinement,good]
    cases prep : Caller.prepared x with
    | false =>
      have pos : ¬ (cap = 0 ∨ left = 0) := by omega
      simp [Signer.call,pos,Caller.observe,inside]
    | true =>
      rw [Signer.readyEq]
      simp only [if_true,Caller.observe,format]
  · rfl

inductive Slot
  | idle | absent | clean | used | partialWipe
  deriving DecidableEq, Repr

def audit : Slot → List Op → Option Slot
  | s,[] => some s
  | .idle,.request ok::xs => audit (if ok then .clean else .absent) xs
  | .clean,.draw::xs => audit .used xs
  | .used,.wipeTrial::xs => audit .partialWipe xs
  | .partialWipe,.wipeHash::xs => audit .clean xs
  | .clean,.close::xs | .used,.close::xs | .absent,.close::xs => audit .idle xs
  | _,_ => none

theorem visitSafety (t : Nat → Event Buffer) (j n : Nat) :
    audit .clean (visits t j n ++ [.close]) = some .idle := by
  induction n generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [visits]
    split
    · exact ih (j+1)
    · rfl

theorem balanced (m : Mode) (x : Caller.Input) (t : Nat → Event Buffer)
    (start left cap : Nat) : audit .idle (calls m x t start left cap) = some .idle := by
  unfold calls
  split
  · split
    · rename_i prep
      have live : x.allocated = true := by simp [Caller.prepared] at prep; exact prep.1.1
      rw [live]
      exact visitSafety t start (min cap left)
    · cases x.allocated <;> rfl
  · rfl

theorem paired (m : Mode) (x : Caller.Input) (t u : Nat → Event Buffer) (start left cap : Nat)
    (used : (Caller.execute m x t start left cap).used = (Caller.execute m x u start left cap).used)
    (status : (Caller.execute m x t start left cap).status = (Caller.execute m x u start left cap).status) :
    calls m x t start left cap = calls m x u start left cap := by
  rw [callsEq,callsEq,used,status]

#print axioms format
#print axioms callsEq
#print axioms balanced
#print axioms paired
end LatticePost.Reference.CSource.Lifetime.Work
