import CandidateGate

/-! Pair jobs without equating candidate contents. The trial classifications
    and provider decisions are premises. The five decoder outcomes and the
    final comparison are derived. Only charged positions need to agree. -/
namespace LatticePost.Reference.CSource.Candidate
open Recovery
open Wire (ProfileId)
open Seeded (Bytes)
set_option maxRecDepth 1536
set_option maxHeartbeats 600000
variable {m : Mode} {i : ProfileId}

def classify (m : Mode) (i : ProfileId) (a : Bytes (capacity m i)) (x : Input m) :=
  x.trial.map (attempt m (prepare m i a).2 (span m i))

def eventKind (r : Signer.Event Buffer) : Signer.Event Unit :=
  r.map (Option.map fun _ => ())

def visible (s : Step) :=
  (eventKind s.event, s.report.map Control.observation)

/-- Agreement on external outcomes is needed only if both calls actually
    reach recovery. Replies are compared at their own candidate inputs. -/
def Compatible (m : Mode) (i : ProfileId) (a : Bytes (capacity m i)) (pk : Buffer)
    (x y : Input m) : Prop :=
  classify m i a x = classify m i a y ∧
  ∀ u v, x.trial = some u → y.trial = some v → Reaches m i a u → Reaches m i a v →
    x.provider.key = y.provider.key ∧ x.provider.context = y.provider.context ∧
    (x.provider.init = 1 ↔ y.provider.init = 1) ∧
    (ready x.provider →
      let f := frame m (Wire.code i) (List.ofFn a)
      let l := x.provider.verify m pk (packet m i a u) f
      let r := y.provider.verify m pk (packet m i a v) f
      (l = 1 ↔ r = 1) ∧ (l = 0 ↔ r = 0))

theorem pairedStep (a : Bytes (capacity m i)) (pk : Buffer)
    (key : pk.length = (layout m).publicBytes) (x y : Input m)
    (same : Compatible m i a pk x y) :
    visible (step m i a pk x) = visible (step m i a pk y) := by
  obtain ⟨l,e⟩ := x
  obtain ⟨r,f⟩ := y
  obtain ⟨kind,env⟩ := same
  cases l <;> cases r <;> simp [classify] at kind
  · rfl
  rename_i u v
  by_cases hit : Reaches m i a u
  · have other : Reaches m i a v := kind.symm.trans hit
    obtain ⟨pub,ctx,init,reply⟩ := env u v rfl rfl hit other
    have eq := Control.paired m i pk _ _ a (beforeVerification _ _ _ _ key u hit)
      (beforeVerification _ _ _ _ key v other) e f pub ctx init reply
    have status := congrArg Prod.fst eq
    have output := congrArg (fun a => a.2.1) eq
    simp only [Control.observation] at status output
    unfold Reaches at hit other
    simp only [visible,step,hit,other,if_true,Option.map_some,eq,Recovery.gate,status,output]
    split <;> rfl
  · unfold Reaches at hit
    simp only [step,← kind,if_neg hit]

/-- Observe only the used portion of the tape. The original signature
    returned to the caller is an explicit output, excluded from this
    comparison of control effects. -/
def history (m : Mode) (i : ProfileId) (a : Bytes (capacity m i)) (pk : Buffer)
    (xs : Nat → Input m) (start space : Nat) :=
  let r := Signer.run (tape m i a pk xs) start space
  (List.range' start r.used).map (fun j => visible (step m i a pk (xs j)))

def outcome (r : Signer.Result Buffer) : Signer.Result Unit :=
  ⟨r.used,match r.status with
    | .sent _ => .sent ()
    | .invalid => .invalid
    | .exhausted => .exhausted
    | .error => .error⟩

theorem effect (x y : Nat → Signer.Event Buffer) (start space : Nat)
    (same : ∀ j, j < (Signer.run x start space).used →
      eventKind (x (start+j)) = eventKind (y (start+j))) :
    outcome (Signer.run x start space) = outcome (Signer.run y start space) := by
  induction space generalizing start with
  | zero => rfl
  | succ n ih =>
    have first : eventKind (x start) = eventKind (y start) := by
      apply same 0
      rw [Signer.run]
      split <;> simp [Signer.bump]
    rw [Signer.run] at same ⊢
    conv => rhs; rw [Signer.run]
    cases l : x start <;> cases r : y start <;>
      simp [eventKind,l,r] at first
    · rfl
    rename_i u v
    cases u <;> cases v <;> simp at first
    · have tail := ih (start+1) (by
        intro j hj
        rw [show start+1+j = start+(j+1) by omega]
        apply same
        rw [l]
        exact Nat.succ_lt_succ hj)
      exact congrArg Signer.bump tail
    · rfl

theorem pairedRun (a : Bytes (capacity m i)) (pk : Buffer)
    (key : pk.length = (layout m).publicBytes) (x y : Nat → Input m)
    (start space left : Nat)
    (same : ∀ j, j < (Signer.run (tape m i a pk x) start space).used →
      Compatible m i a pk (x (start+j)) (y (start+j))) :
    let l := Signer.run (tape m i a pk x) start space
    let r := Signer.run (tape m i a pk y) start space
    outcome l = outcome r ∧ Signer.after left l = Signer.after left r ∧
      history m i a pk x start space = history m i a pk y start space := by
  have eq := effect (tape m i a pk x) (tape m i a pk y) start space
    (fun j h => congrArg Prod.fst (pairedStep a pk key _ _ (same j h)))
  have used := congrArg Signer.Result.used eq
  simp only [outcome] at used
  have charged (s : Signer.Result Buffer) : Signer.after left s = Signer.after left (outcome s) := by
    cases s with
    | mk n st => cases st <;> rfl
  refine ⟨eq,(charged _).trans ((congrArg (Signer.after left) eq).trans (charged _).symm),?_⟩
  unfold history
  simp only [← used]
  apply List.map_congr_left
  intro j member
  have bounds := List.mem_range'.mp member
  have h := same (j-start) (by omega)
  rw [show start+(j-start) = j by omega] at h
  exact pairedStep a pk key _ _ h

#print axioms pairedStep
#print axioms effect
#print axioms pairedRun
end LatticePost.Reference.CSource.Candidate
