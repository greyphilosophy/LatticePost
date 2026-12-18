import CandidateRecovery

/-! The signing boundary prior to publication. A verifier failure consumes
    a charged attempt, stops the job and retires the key. In particular a
    future successful attempt cannot turn that error into a signature. -/
namespace LatticePost.Reference.CSource.Candidate
open Recovery
open Wire (ProfileId)
open Seeded (Bytes)
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

variable {m : Mode} {i : ProfileId}

/-- Packet contents need never be shared between the two executions. -/
structure Input (m : Mode) where
  trial : Option (Trial m)
  provider : Provider

/-- No trial represents a failure before the finishing pass. -/
structure Step where
  event : Signer.Event Buffer
  report : Option Report

def step (m : Mode) (i : ProfileId) (a : Bytes (capacity m i)) (pk : Buffer)
    (x : Input m) : Step :=
  match x.trial with
  | none => ⟨none,none⟩
  | some t =>
    let code := attempt m (prepare m i a).2 (span m i) t
    if code = 1 then
      let xs := packet m i a t
      let r := Control.call m x.provider i pk xs
      let g := Recovery.gate m (List.ofFn a) xs r
      ⟨if g.1 = 1 then some (some g.2) else none, some r⟩
    else if code = -2 then ⟨none,none⟩ else ⟨some none,none⟩

def allows (m : Mode) (i : ProfileId) (a : Bytes (capacity m i)) (pk : Buffer)
    (e : Provider) (t : Trial m) :=
  ready e ∧ e.verify m pk (packet m i a t) (frame m (Wire.code i) (List.ofFn a)) = 1

theorem release (a : Bytes (capacity m i)) (pk : Buffer)
    (key : pk.length = (layout m).publicBytes) (t : Trial m) (hit : Reaches m i a t)
    (e : Provider) (ok : allows m i a pk e t) :
    step m i a pk ⟨some t,e⟩ =
      ⟨some (some (packet m i a t)),some (published m i pk (packet m i a t) a)⟩ := by
  have g := beforeVerification m i a pk key t hit
  have r := g.issue e ok.1 ok.2
  unfold Reaches at hit
  simp only [step,hit,if_true,Control.call,Control.refinement]
  rw [← request,r.2,r.1]
  rfl

theorem refusal (a : Bytes (capacity m i)) (pk : Buffer)
    (key : pk.length = (layout m).publicBytes) (t : Trial m) (hit : Reaches m i a t)
    (e : Provider) (no : ¬ allows m i a pk e t) :
    let r := Control.call m e i pk (packet m i a t)
    step m i a pk ⟨some t,e⟩ = ⟨none,some r⟩ ∧
    r.output = some (zeros (capacity m i)) ∧
    r.decisions = publicTrace i (layout m).count a := by
  have g := beforeVerification m i a pk key t hit
  have block := Control.blocked m e i pk _ a g no
  refine ⟨?_,block.2.1,publicDecisions _ _ _ _ key t hit e⟩
  unfold Reaches at hit
  simp [step,hit,block.2.2]

/-- The comparison branch can only be reached with the intended message.
    Its outcome needs no independent leakage assumption on this path. -/
theorem comparison (a : Bytes (capacity m i)) (pk : Buffer)
    (key : pk.length = (layout m).publicBytes) (x : Input m) (r : Report)
    (obs : (step m i a pk x).report = some r) :
    r.decisions = publicTrace i (layout m).count a ∧
      (r.status = 1 → r.output = some (List.ofFn a)) ∧
      (r.status ≠ 1 → r.output = some (zeros (capacity m i))) := by
  obtain ⟨trial,e⟩ := x
  cases trial with
  | none => simp [step] at obs
  | some t =>
    by_cases hit : Reaches m i a t
    · by_cases yes : allows m i a pk e t
      · rw [release a pk key t hit e yes] at obs
        cases obs
        simp [published]
      · obtain ⟨eq,cleared,dec⟩ := refusal a pk key t hit e yes
        rw [eq] at obs
        cases obs
        have fail := (Control.blocked m e i pk _ a (beforeVerification _ _ _ _ key t hit) yes).1
        exact ⟨dec,fun ok => False.elim (fail ok),fun _ => cleared⟩
    · unfold Reaches at hit
      simp only [step,if_neg hit] at obs
      split at obs <;> contradiction

def tape (m : Mode) (i : ProfileId) (a : Bytes (capacity m i)) (pk : Buffer)
    (xs : Nat → Input m) (j : Nat) := (step m i a pk (xs j)).event

theorem stopAt (events : Nat → Signer.Event Buffer) (start space k : Nat)
    (fits : k < space) (earlier : Signer.retries events start k)
    (fatal : events (start+k) = none) :
    Signer.run events start space = ⟨k+1,.error⟩ := by
  induction k generalizing start space with
  | zero =>
    cases space with
    | zero => omega
    | succ n => simp [Signer.run,show events start = none from fatal]
  | succ k ih =>
    cases space with
    | zero => omega
    | succ n =>
      obtain ⟨retry,rest⟩ := (Signer.nextRetries events start k).mp earlier
      rw [show start+(k+1) = start+1+k by omega] at fatal
      rw [Signer.run,retry]
      exact congrArg Signer.bump (ih (start+1) n (by omega) rest fatal)

theorem refusalStops (a : Bytes (capacity m i)) (pk : Buffer)
    (key : pk.length = (layout m).publicBytes) (xs : Nat → Input m)
    (start left cap k : Nat) (fits : k < min cap left)
    (prior : Signer.retries (tape m i a pk xs) start k)
    (t : Trial m) (e : Provider) (atK : xs (start+k) = ⟨some t,e⟩)
    (hit : Reaches m i a t) (no : ¬ allows m i a pk e t) :
    let r := Signer.call true true (tape m i a pk xs) start left cap
    r = ⟨k+1,.error⟩ ∧ Signer.after left r = 0 ∧
    Signer.output (zeros (layout m).signatureBytes) r = zeros (layout m).signatureBytes := by
  have error : tape m i a pk xs (start+k) = none := by
    rw [tape,atK,(refusal a pk key t hit e no).1]
  have eq := stopAt _ start _ k fits prior error
  have ne : ¬ (cap = 0 ∨ left = 0) := by omega
  simp [Signer.call,ne,eq,Signer.after,Signer.output]

#print axioms release
#print axioms refusal
#print axioms comparison
#print axioms stopAt
#print axioms refusalStops
end LatticePost.Reference.CSource.Candidate
