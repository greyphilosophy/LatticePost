import CallerLoop

/-! One charged position. Failure of either attempt XOF, missing sampler
    bytes and recovery refusal are fatal. Only an ordinary rejection retries.
    The sampled bytes are irrelevant when the random call fails. -/
namespace LatticePost.Reference.CSource.Caller
open Recovery (Buffer Mode Provider Report Guarantee capacity)
open Seeded (Bytes)
open Wire (ProfileId)
set_option maxHeartbeats 800000

abbrev Trial (n : Nat) := Bytes n → Option (Bool × Buffer)

structure Draw (n : Nat) where
  random : Int
  bytes : Bytes n
  seedOK : Bool
  streamOK : Bool
  provider : Provider

variable {n : Nat} {m : Mode} {i : ProfileId}

def complete (x : Draw n) := x.random = 1 ∧ x.seedOK = true ∧ x.streamOK = true

def attempt (f : Trial n) (x : Draw n) :=
  if Source.randomFailed x.random then none
  else if !x.seedOK || !x.streamOK then none
  else f x.bytes

theorem attemptEq (f : Trial n) (x : Draw n) (r : Bool × Buffer) :
    attempt f x = some r ↔ complete x ∧ f x.bytes = some r := by
  by_cases h : x.random = 1 <;> cases s : x.seedOK <;> cases t : x.streamOK <;>
    simp [attempt,Source.randomFailed,h,s,t,complete]

def status : Option (Bool × Buffer) → Int
  | none => -2
  | some (accept,_) => if accept then 1 else 0

def submit (msg sig : Buffer) (r : Report) : Signer.Event Buffer :=
  let comparison : Int := if r.output = some msg then 0 else 1
  if Source.publish r.status comparison then some (some sig) else none

theorem submitEq (m : Mode) (msg sig : Buffer) (r : Report) :
    submit msg sig r =
      let g := Recovery.gate m msg sig r
      if g.1 = 1 then some (some g.2) else none := by
  by_cases h : r.status = 1 <;> by_cases eq : r.output = some msg <;>
    simp [submit,Source.publish,Recovery.gate,h,eq]

def step (m : Mode) (i : ProfileId) (msg : Bytes (capacity m i)) (pk : Buffer)
    (f : Trial n) (x : Draw n) : Candidate.Step :=
  let a := attempt f x
  if Source.candidate (status a) then
    let sig := (a.getD (false,[])).2
    let r := Recovery.Control.call m x.provider i pk sig
    ⟨submit (List.ofFn msg) sig r,some r⟩
  else if Source.fatal (status a) then ⟨none,none⟩ else ⟨some none,none⟩

def permits (m : Mode) (i : ProfileId) (msg : Bytes (capacity m i)) (pk sig : Buffer)
    (e : Provider) :=
  Recovery.ready e ∧ e.verify m pk sig (Recovery.frame m (Wire.code i) (List.ofFn msg)) = 1

def Correct (m : Mode) (i : ProfileId) (msg : Bytes (capacity m i)) (pk : Buffer)
    (f : Trial n) (judge : Buffer → Prop) :=
  ∀ b sig, f b = some (true,sig) → Guarantee m i pk sig msg ∧ judge sig

variable {msg : Bytes (capacity m i)} {pk : Buffer} {f : Trial n} {judge : Buffer → Prop}

theorem issued (h : Correct m i msg pk f judge) (x : Draw n) (sig : Buffer)
    (hit : attempt f x = some (true,sig)) (yes : permits m i msg pk sig x.provider) :
    step m i msg pk f x =
      ⟨some (some sig),some (Recovery.published m i pk sig msg)⟩ := by
  have g := (h _ _ ((attemptEq ..).mp hit).2).1
  have r := g.issue x.provider yes.1 yes.2
  simp only [step,hit,status,Source.candidate,if_true,decide_true,Option.getD_some]
  rw [submitEq m,Recovery.Control.call,Recovery.Control.refinement,← Recovery.request,r.2,r.1]
  rfl

theorem refused (h : Correct m i msg pk f judge) (x : Draw n) (sig : Buffer)
    (hit : attempt f x = some (true,sig)) (no : ¬ permits m i msg pk sig x.provider) :
    let r := Recovery.Control.call m x.provider i pk sig
    step m i msg pk f x = ⟨none,some r⟩ ∧
    r.output = some (Recovery.zeros (capacity m i)) := by
  have g := (h _ _ ((attemptEq ..).mp hit).2).1
  have block := Recovery.Control.blocked m x.provider i pk sig msg g no
  refine ⟨?_,block.2.1⟩
  simp only [step,hit,status,Source.candidate,if_true,decide_true,Option.getD_some]
  rw [submitEq m,block.2.2]
  rfl

theorem retry (x : Draw n) :
    (step m i msg pk f x).event = some none ↔
      complete x ∧ ∃ suffix, f x.bytes = some (false,suffix) := by
  have eq : (complete x ∧ ∃ suffix, f x.bytes = some (false,suffix)) ↔
      ∃ suffix, attempt f x = some (false,suffix) := by
    simp only [attemptEq,exists_and_left]
  rw [eq]
  cases ha : attempt f x with
  | none => simp [step,ha,status,Source.candidate,Source.fatal]
  | some a =>
    obtain ⟨flag,sig⟩ := a
    cases flag <;> simp [step,ha,status,Source.candidate,Source.fatal,submit]

theorem sent (h : Correct m i msg pk f judge) (x : Draw n) (sig : Buffer) :
    (step m i msg pk f x).event = some (some sig) ↔
      complete x ∧ f x.bytes = some (true,sig) ∧ permits m i msg pk sig x.provider := by
  rw [← and_assoc,← attemptEq]
  constructor
  · intro ok
    cases ha : attempt f x with
    | none => simp [step,ha,status,Source.candidate,Source.fatal] at ok
    | some a =>
      obtain ⟨flag,xs⟩ := a
      cases flag with
      | false => simp [step,ha,status,Source.candidate,Source.fatal] at ok
      | true =>
        by_cases yes : permits m i msg pk xs x.provider
        · rw [issued h x xs ha yes] at ok
          cases ok
          exact ⟨rfl,yes⟩
        · rw [(refused h x xs ha yes).1] at ok
          contradiction
  · rintro ⟨a,b⟩
    rw [issued h x sig a b]

#print axioms issued
#print axioms refused
#print axioms retry
#print axioms sent
end LatticePost.Reference.CSource.Caller
