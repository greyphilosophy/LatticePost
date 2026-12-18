import CallerFailure

/-! Compare only charged draws. Assume matching external outcomes when
    reached and matching attempt classifications. The recovery branches,
    including the final byte comparison, are then consequences. -/
namespace LatticePost.Reference.CSource.Caller
open Recovery
open Seeded (Bytes)
open Wire (ProfileId)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {n : Nat} {m : Mode} {i : ProfileId}
variable {msg : Bytes (capacity m i)} {pk : Buffer} {f g : Trial n} {p q : Buffer → Prop}

inductive Path
  | randomError | seedError | streamError | result (status : Int)

def path (f : Trial n) (x : Draw n) :=
  if Source.randomFailed x.random then Path.randomError
  else if !x.seedOK then Path.seedError
  else if !x.streamOK then Path.streamError
  else Path.result (status (f x.bytes))

def endCode : Path → Int
  | .result s => s
  | _ => -2

theorem pathEq (f : Trial n) (x : Draw n) : status (attempt f x) = endCode (path f x) := by
  unfold path attempt
  cases Source.randomFailed x.random <;> cases x.seedOK <;> cases x.streamOK <;> rfl

def Compatible (m : Mode) (i : ProfileId) (msg : Bytes (capacity m i)) (pk : Buffer)
    (f g : Trial n) (x y : Draw n) : Prop :=
  path f x = path g y ∧
  ∀ u v, attempt f x = some (true,u) → attempt g y = some (true,v) →
    x.provider.key = y.provider.key ∧ x.provider.context = y.provider.context ∧
    (x.provider.init = 1 ↔ y.provider.init = 1) ∧
    (ready x.provider →
      let body := frame m (Wire.code i) (List.ofFn msg)
      let l := x.provider.verify m pk u body
      let r := y.provider.verify m pk v body
      (l = 1 ↔ r = 1) ∧ (l = 0 ↔ r = 0))

private theorem visibleSubmit (msg u v : Buffer) (r t : Report)
    (eq : Control.observation r = Control.observation t) :
    Candidate.visible ⟨submit msg u r,some r⟩ =
    Candidate.visible ⟨submit msg v t,some t⟩ := by
  have codeEq := congrArg Prod.fst eq
  have outEq := congrArg (fun a => a.2.1) eq
  simp only [Control.observation] at codeEq outEq
  simp only [Candidate.visible,Option.map_some,submit,codeEq,outEq,eq]
  split <;> split <;> rfl

theorem pairedStep (a : Correct m i msg pk f p) (b : Correct m i msg pk g q)
    (x y : Draw n) (same : Compatible m i msg pk f g x y) :
    Candidate.visible (step m i msg pk f x) = Candidate.visible (step m i msg pk g y) := by
  have result : status (attempt f x) = status (attempt g y) := by
    rw [pathEq,pathEq,same.1]
  cases l : attempt f x with
  | none =>
    rw [l] at result
    simp only [step,l,← result]; simp [status,Source.candidate,Source.fatal]
  | some r =>
    obtain ⟨ok,u⟩ := r
    cases ok with
    | false =>
      rw [l] at result
      simp only [step,l,← result]; simp [status,Source.candidate,Source.fatal]
    | true =>
      obtain ⟨v,r⟩ : ∃ v, attempt g y = some (true,v) := by
        rw [l] at result
        cases z : attempt g y with
        | none => rw [z] at result; contradiction
        | some h =>
          obtain ⟨flag,v⟩ := h
          cases flag <;> simp [z,status] at result ⊢
      obtain ⟨key,ctx,init,reply⟩ := same.2 u v l r
      have eq := Control.paired m i pk u v msg (a _ _ ((attemptEq ..).mp l).2).1
        (b _ _ ((attemptEq ..).mp r).2).1 x.provider y.provider key ctx init reply
      simp only [step,l,r,status,Source.candidate,if_true,decide_true,Option.getD_some]
      exact visibleSubmit _ _ _ _ _ eq

def history (m : Mode) (i : ProfileId) (msg : Bytes (capacity m i)) (pk : Buffer)
    (f : Trial n) (xs : Nat → Draw n) (start used : Nat) :=
  (List.range' start used).map fun j =>
    (path f (xs j),Candidate.visible (step m i msg pk f (xs j)))

theorem paired (a : Correct m i msg pk f p) (b : Correct m i msg pk g q)
    (x y : Nat → Draw n) (start left cap : Nat)
    (same : ∀ j, j < (sign m i msg pk f x true true start left cap).used →
      Compatible m i msg pk f g (x (start+j)) (y (start+j))) :
    let l := sign m i msg pk f x true true start left cap
    let r := sign m i msg pk g y true true start left cap
    l.used = r.used ∧ l.left = r.left ∧ l.status = r.status ∧
      history m i msg pk f x start l.used = history m i msg pk g y start r.used := by
  simp only [signEq,Bool.true_and,Signer.readyEq,observe] at same ⊢
  have eq := Candidate.effect (tape m i msg pk f x) (tape m i msg pk g y) start (min cap left)
    (fun j h => congrArg Prod.fst (pairedStep a b _ _ (same j h)))
  have used := congrArg Signer.Result.used eq
  simp only [Candidate.outcome] at used
  have count (s : Signer.Result Buffer) :
      Signer.after left s = Signer.after left (Candidate.outcome s) := by
    obtain ⟨u,st⟩ := s
    cases st <;> rfl
  have view (s : Signer.Result Buffer) : code s.status =
      (match (Candidate.outcome s).status with
      | .invalid => 0 | .error => -2 | .exhausted => -1 | .sent _ => 1) := by
    obtain ⟨u,st⟩ := s
    cases st <;> rfl
  refine ⟨used,by rw [count,count (Signer.run (tape m i msg pk g y) _ _),eq],
    by rw [view,view (Signer.run (tape m i msg pk g y) _ _),eq],?_⟩
  rw [← used]
  apply List.map_congr_left
  intro j mem
  have bound := List.mem_range'.mp mem
  have h := same (j-start) (by omega)
  rw [show start+(j-start) = j by omega] at h
  exact Prod.ext h.1 (pairedStep a b _ _ h)

#print axioms pairedStep
#print axioms paired
end LatticePost.Reference.CSource.Caller
