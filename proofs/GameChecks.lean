import Theorem1

/-! Exact checks on small complete games, independent of the large parameters. -/
namespace LatticePost.ClassicalGame.Examples
open PointMass

abbrev Toy := Play Bool Bool Bool Bool
def coins := [false,true]
def oracles : List (Table Bool Bool) := [fun _ => false, fun _ => true, id, Bool.not]

def reports : Rules Bool Bool Bool Bool Bool :=
  ⟨fun _ d => d, fun _ _ v => some v⟩

def prior : Toy := .ask false fun v =>
  .sign true fun o => .stop (o == some v)

def winCount (s : Step Bool Bool Bool Bool Bool) (p : Toy) :=
  total oracles (score coins coins s p 1)

/-- A prior query can make the two games distinguishable. There are four
    tables and four tapes. The real answer matches the prior read in 12
    cases versus eight for an independent challenge. -/
theorem priorMatters :
    winCount (real reports) prior = 12 ∧ winCount (fresh reports) prior = 8 := by
  decide +kernel

def gate : Rules Bool Bool Bool Bool Bool :=
  ⟨fun msg _ => msg,fun _ _ v => if v then some true else none⟩

def observeFailure : Toy := .sign false fun
  | none => .ask false fun v => .stop v
  | some _ => .stop false

def observeSuccess : Toy := .sign false fun
  | none => .stop false
  | some _ => .ask false fun v => .stop v

/-- Rejection preserves the old value. A spurious write would change the
    count from two to zero. Acceptance must overwrite an existing entry. -/
theorem writesMatter :
    score coins coins (fresh gate) observeFailure 1 (fun _ => true) = 2 ∧
    score coins coins (alwaysWrite gate) observeFailure 1 (fun _ => true) = 0 ∧
    score coins coins (fresh gate) observeSuccess 1 (fun _ => false) = 2 := by
  decide +kernel

def switch : Toy := .sign false fun
  | none => .sign true fun v => .stop (v == some true)
  | some _ => .ask false fun v => .stop v

/-- The prior rejection can steer a later request. An early success leaves
    four unused second-attempt tapes. A too-small budget must be rejected. -/
theorem branching :
    score coins coins (fresh gate) switch 2 (fun _ => false) = 12 ∧
    score coins coins (real gate) switch 2 id = 16 ∧
    Fits switch 1 2 ∧ ¬Fits switch 1 1 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · rw [switch,Fits]
    exact ⟨by decide,fun o => by
      cases o <;> rw [Fits] <;> exact ⟨by decide, fun _ => True.intro⟩⟩
  · intro h
    have next := (show 0 < 1 ∧ _ from h).2 none
    exact Nat.lt_irrefl 0 next.1

/-- The cap returns exactly one outcome per call. In particular the last
    success and terminal failure have the same count, with different tags. -/
theorem twoTrials (msg : Request) (k : Nat → Option Signature → Test) :
    retriesFor msg k 2 0 = .sign msg (fun
      | some o => k 1 (some o)
      | none => .sign msg fun
        | some o => k 2 (some o)
        | none => k 2 none) := by
  rw [retriesFor]
  apply congrArg (Play.sign msg)
  funext x
  cases x with
  | some _ => rfl
  | none =>
    simp only [retriesFor]
    apply congrArg (Play.sign msg)
    funext y
    cases y <;> rfl

#print axioms priorMatters
#print axioms writesMatter
#print axioms branching
#print axioms twoTrials
end LatticePost.ClassicalGame.Examples
