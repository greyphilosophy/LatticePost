/-! Finite semantics for the public lp_sign retry loop. One indexed event
    per charged attempt. No independence or eventual-success assumption. -/
namespace LatticePost.Reference.Signer
variable {α : Type}

/-- none is a fatal event. some none is a retry. -/
abbrev Event (α : Type) := Option (Option α)

inductive Status (α : Type)
  | invalid
  | exhausted
  | error
  | sent (value : α)
  deriving DecidableEq, Repr

structure Result (α : Type) where
  used : Nat
  status : Status α
  deriving DecidableEq, Repr

def bump (r : Result α) : Result α := ⟨r.used+1,r.status⟩

def run (t : Nat → Event α) : Nat → Nat → Result α
  | _,0 => ⟨0,.exhausted⟩
  | j,n+1 =>
    match t j with
    | none => ⟨1,.error⟩
    | some none => bump (run t (j+1) n)
    | some (some x) => ⟨1,.sent x⟩

def after (left : Nat) (r : Result α) : Nat :=
  match r.status with
  | .error => 0
  | _ => left-r.used

/-- Check inputs before the budget, and the budget before preparation.
    A failure before the first random draw still disables the signer. -/
def call (valid ready : Bool) (t : Nat → Event α) (j left cap : Nat) : Result α :=
  if !valid then ⟨0,.invalid⟩
  else if cap = 0 ∨ left = 0 then ⟨0,.exhausted⟩
  else if ready then run t j (min cap left) else ⟨0,.error⟩

def output (zero : α) (r : Result α) :=
  match r.status with
  | .sent x => x
  | _ => zero

theorem clearing (z : α) (r : Result α) (h : ∀ x, r.status ≠ .sent x) :
    output z r = z := by
  unfold output
  split <;> first | rfl | exact False.elim (h _ ‹_›)

theorem disabled {r : Result α} (h : r.status = .error) (t : Nat → Event α)
    (ready : Bool) (j cap left : Nat) :
    after left r = 0 ∧ call true ready t j (after left r) cap = ⟨0,.exhausted⟩ := by
  simp [after,h,call]

theorem bounded (t : Nat → Event α) (j n : Nat) : (run t j n).used ≤ n := by
  induction n generalizing j with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [run]
    cases t j with
    | none => exact Nat.le_add_left 1 n
    | some v =>
      cases v with
      | none => exact Nat.succ_le_succ (ih _)
      | some x => exact Nat.le_add_left 1 n

theorem budget (valid ready : Bool) (t : Nat → Event α) (j left cap : Nat) :
    let r := call valid ready t j left cap
    r.used ≤ cap ∧ after left r + r.used ≤ left ∧
    (r.status ≠ .error → after left r + r.used = left) := by
  let r := call valid ready t j left cap
  have h : r.used ≤ min cap left := by
    unfold r call
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    split
    · exact bounded ..
    · exact Nat.zero_le _
  change r.used ≤ cap ∧ after left r + r.used ≤ left ∧ _
  refine ⟨by omega,?_⟩
  change _ ∧ (r.status ≠ .error → after left r + r.used = left)
  cases eq : r.status <;> simp [after,eq] <;> omega

def retries (t : Nat → Event α) (j n : Nat) := ∀ k, k < n → t (j+k) = some none

theorem nextRetries (t : Nat → Event α) (j n : Nat) :
    retries t j (n+1) ↔ t j = some none ∧ retries t (j+1) n := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.zero_lt_succ _),fun k hk => by
      rw [show j+1+k = j+(k+1) by omega]; exact h _ (by omega)⟩
  · rintro ⟨h,r⟩ (_|k) hk
    · exact h
    rw [show j+(k+1) = j+1+k by omega]
    exact r k (by omega)

/-- A complete characterization, including the first fatal or release
    index. No event beyond that index influences the result. -/
theorem trace (t : Nat → Event α) (j n : Nat) :
    let r := run t j n
    match r.status with
    | .invalid => False
    | .exhausted => r.used = n ∧ retries t j n
    | .error => ∃ k, k < n ∧ r.used = k+1 ∧ retries t j k ∧ t (j+k) = none
    | .sent x => ∃ k, k < n ∧ r.used = k+1 ∧ retries t j k ∧ t (j+k) = some (some x) := by
  induction n generalizing j with
  | zero => exact ⟨rfl,fun k h => by omega⟩
  | succ n ih =>
    rw [run]
    cases e : t j with
    | none => exact ⟨0,by omega,rfl,fun _ h => by omega,e⟩
    | some v =>
      cases v with
      | some x => exact ⟨0,by omega,rfl,fun _ h => by omega,e⟩
      | none =>
        specialize ih (j+1)
        generalize run t (j+1) n = r at ih ⊢
        cases r with | mk u s =>
          cases s <;> dsimp only [bump] at ih ⊢
          · exact ⟨congrArg Nat.succ ih.1,(nextRetries ..).mpr ⟨e,ih.2⟩⟩
          all_goals
            obtain ⟨k,hk,eq,rs,x⟩ := ih
            exact ⟨k+1,by omega,by omega,(nextRetries ..).mpr ⟨e,rs⟩,by
              rw [show j+(k+1) = j+1+k by omega]; exact x⟩

#print axioms clearing
#print axioms disabled
#print axioms budget
#print axioms trace
end LatticePost.Reference.Signer
