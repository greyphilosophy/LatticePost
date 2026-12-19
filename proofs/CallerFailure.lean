import CallerRelease

/-! Classify non-release paths, including preparation, shortage and
    provider failures. An error consumes all remaining key allowance. -/
namespace LatticePost.Reference.CSource.Caller
open Recovery (Mode Buffer capacity layout zeros)
open Seeded (Bytes)
open Wire (ProfileId)
set_option maxHeartbeats 1200000

variable {n : Nat} {m : Mode} {i : ProfileId}
variable {msg : Bytes (capacity m i)} {pk : Buffer} {f : Trial n} {judge : Buffer → Prop}

def cause (m : Mode) (i : ProfileId) (msg : Bytes (capacity m i)) (pk : Buffer)
    (f : Trial n) (x : Draw n) : Prop :=
  ¬ complete x ∨ f x.bytes = none ∨
    ∃ sig, f x.bytes = some (true,sig) ∧ ¬ permits m i msg pk sig x.provider

theorem fatalIff (h : Correct m i msg pk f judge) (x : Draw n) :
    (step m i msg pk f x).event = none ↔ cause m i msg pk f x := by
  have eq : (step m i msg pk f x).event = none ↔
      ¬ declined f x ∧ ¬ ∃ sig, complete x ∧ f x.bytes = some (true,sig) ∧
        permits m i msg pk sig x.provider := by
    simp only [declined,← retry (m := m) (i := i) (msg := msg) (pk := pk),← sent h]
    cases (step m i msg pk f x).event with
    | none => simp
    | some a => cases a <;> simp
  rw [eq]
  by_cases ok : complete x
  · cases ans : f x.bytes with
    | none => simp [cause,declined,ans,ok]
    | some p =>
      obtain ⟨flag,buf⟩ := p
      cases flag <;> simp [cause,declined,ans,ok]
  · simp [cause,declined,ok]

theorem preparation (xs : Nat → Draw n) (alloc hash : Bool) (start left cap : Nat)
    (room : 0 < min cap left) (bad : (alloc && hash) = false) :
    sign m i msg pk f xs alloc hash start left cap =
      ⟨0,0,-2,some (zeros (layout m).signatureBytes)⟩ := by
  have ne : ¬ (cap = 0 ∨ left = 0) := by omega
  rw [signEq,bad,Signer.call]
  simp only [Bool.not_true,Bool.false_eq_true,if_false,ne]
  rfl

theorem stops (h : Correct m i msg pk f judge) (xs : Nat → Draw n) (start left cap k : Nat)
    (fits : k < min cap left) (prior : ∀ j, j < k → declined f (xs (start+j)))
    (failure : cause m i msg pk f (xs (start+k))) :
    sign m i msg pk f xs true true start left cap =
      ⟨k+1,0,-2,some (zeros (layout m).signatureBytes)⟩ := by
  have before : Signer.retries (tape m i msg pk f xs) start k :=
    fun j hj => (retry _).mpr (prior j hj)
  have eq := Candidate.stopAt _ _ _ k fits before ((fatalIff h _).mpr failure)
  rw [signEq,Bool.true_and,Signer.readyEq,eq]
  rfl

theorem exhaustion (xs : Nat → Draw n) (start left cap : Nat) :
    let r := sign m i msg pk f xs true true start left cap
    r.status = -1 ↔ ∀ j, j < min cap left → declined f (xs (start+j)) := by
  rw [signEq,Bool.true_and,Signer.readyEq]
  let t := tape m i msg pk f xs
  let z := Signer.run t start (min cap left)
  change code z.status = -1 ↔ _
  constructor
  · intro h
    have ex : z.status = .exhausted := by
      cases e : z.status <;> simp [e,code] at h ⊢
    have history := (Signer.exhausted t start (min cap left) ex).2
    exact fun j hj => (retry _).mp (history j hj)
  · intro all
    have retried : Signer.retries t start (min cap left) := fun j hj => (retry _).mpr (all j hj)
    have trace := Signer.trace t start (min cap left)
    change code (Signer.run t start (min cap left)).status = -1
    generalize Signer.run t start (min cap left) = r at trace ⊢
    obtain ⟨used,st⟩ := r
    cases st <;> simp only at trace
    · rfl
    all_goals
      obtain ⟨k,hk,_,_,last⟩ := trace
      rw [retried k hk] at last
      cases last

#print axioms fatalIff
#print axioms preparation
#print axioms stops
#print axioms exhaustion
end LatticePost.Reference.CSource.Caller
