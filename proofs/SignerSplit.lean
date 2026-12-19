import SignerLoop

/-! A caller may divide a valid job into chunks, resuming exclusively
    after exhaustion. The same indexed tape and initial budget are used. -/
namespace LatticePost.Reference.Signer
variable {α : Type}

def prefixCost (k : Nat) (r : Result α) : Result α := ⟨k+r.used,r.status⟩

def resume (t : Nat → Event α) (j n : Nat) (r : Result α) : Result α :=
  match r.status with
  | .exhausted => prefixCost r.used (run t (j+r.used) n)
  | _ => r

theorem resumeBump (t : Nat → Event α) (j n : Nat) (r : Result α) :
    resume t j n (bump r) = bump (resume t (j+1) n r) := by
  cases r with | mk u s =>
    cases s <;> simp [resume,bump,prefixCost,show j+(u+1) = j+1+u by omega,Nat.add_right_comm]

theorem splitRun (t : Nat → Event α) (j a b : Nat) :
    run t j (a+b) = resume t j b (run t j a) := by
  induction a generalizing j with
  | zero =>
    simp only [Nat.zero_add,run,resume,prefixCost,Nat.add_zero]
  | succ a ih =>
    rw [Nat.succ_add,run,run]
    cases t j with
    | none => rfl
    | some v =>
      cases v with
      | some => rfl
      | none => rw [resumeBump,ih]

theorem readyEq (t : Nat → Event α) (j left cap : Nat) :
    call true true t j left cap = run t j (min cap left) := by
  simp only [call,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  split
  · rename_i zero
    rw [show min cap left = 0 by omega,run]
  · rfl

theorem exhausted (t : Nat → Event α) (j n : Nat)
    (e : (run t j n).status = .exhausted) : (run t j n).used = n ∧ retries t j n := by
  have h := trace t j n
  dsimp only at h
  rw [e] at h
  exact h

/-- The second chunk sees exactly the unspent lifetime budget. -/
theorem splitCall (t : Nat → Event α) (j left a b : Nat) :
    let r := call true true t j left a
    call true true t j left (a+b) =
      match r.status with
      | .exhausted => prefixCost r.used
          (call true true t (j+r.used) (after left r) b)
      | _ => r := by
  simp only [readyEq]
  rw [show min (a+b) left = min a left + min b (left-min a left) by omega,splitRun]
  generalize h : run t j (min a left) = r
  cases r with | mk u s =>
    cases s <;> try rfl
    have e := exhausted t j (min a left) (by rw [h])
    rw [h] at e
    have eq : u = min a left := e.1
    subst u
    rfl

theorem release (t : Nat → Event α) {j left cap : Nat} {valid ready : Bool} {x : α}
    (ok : (call valid ready t j left cap).status = .sent x) :
    let r := call valid ready t j left cap
    ∃ k, k < min cap left ∧ r.used = k+1 ∧ retries t j k ∧ t (j+k) = some (some x) := by
  cases valid
  · simp [call] at ok
  cases ready
  · simp [call] at ok
    split at ok <;> contradiction
  rw [readyEq] at ok ⊢
  have h := trace t j (min cap left)
  dsimp only at h
  rw [ok] at h
  exact h

#print axioms splitCall
#print axioms release
end LatticePost.Reference.Signer
