import LifeSession

/-! Constructor observations include all reached branch decisions.
    The workspace result adds cleanup calls to the prior signing history.
    Provider internals and the contents of released signatures are outside
    these control observations. -/
namespace LatticePost.Reference.CSource.Lifetime
open Recovery (Mode Buffer layout)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def tests (f : Test → Bool) : Code → List (Test × Bool)
  | .success | .failure => []
  | .next _ rest => tests f rest
  | .branch t yes no =>
    (t,f t) :: (if f t then tests f yes else tests f no)

def observe {α : Type} (m : Mode) (x : Input) (e : Provider) (pk : Buffer)
    (hashes : Bool) (load : Option α) :=
  let r := construct m x e pk hashes load
  (r.handle.map Handle.left,r.out,r.calls,tests (check m x e (hashes && load.isSome)) program)

theorem reached (m : Mode) (x : Input) (e : Provider) (a b : Bool)
    (agree : eligible m x e = true → a = b) :
    tests (check m x e a) program = tests (check m x e b) program := by
  by_cases same : a = b
  · rw [same]
  have early : ¬ eligible m x e = true := fun ok => same (agree ok)
  simp only [eligible,valid,acquired,publicOK,privateOK,Bool.and_eq_true] at early
  simp only [program,tests,check]
  by_cases out : x.writable = true
  case neg => simp only [if_neg out]
  simp only [if_pos out]
  by_cases live : decide (x.budget ≠ 0) = true
  case neg => simp only [if_neg live]
  simp only [if_pos live]
  by_cases size : decide (x.len = (layout m).publicBytes) = true
  case neg => simp only [if_neg size]
  simp only [if_pos size]
  by_cases key : e.signer = true
  case neg => simp only [if_neg key]
  simp only [if_pos key]
  by_cases raw : e.scratch = true
  case neg => simp only [if_neg raw]
  simp only [if_pos raw]
  by_cases pair : e.pair = true
  case neg => simp only [if_neg pair]
  simp only [if_pos pair]
  by_cases pub : decide (e.publicReply = 1) = true
  case neg => simp only [if_neg pub]
  simp only [if_pos pub]
  by_cases pubLen : decide (e.publicLen = (layout m).publicBytes) = true
  case neg => simp only [if_neg pubLen]
  simp only [if_pos pubLen]
  by_cases priv : decide (e.privateReply = 1) = true
  case neg => simp only [if_neg priv]
  simp only [if_pos priv]
  by_cases privLen : decide (e.privateLen = privateBytes m) = true
  case neg => simp only [if_neg privLen]
  exact False.elim (early ⟨⟨⟨⟨⟨out,live⟩,size⟩,⟨⟨key,raw⟩,pair⟩⟩,⟨pub,pubLen⟩⟩,⟨priv,privLen⟩⟩)

theorem sameConstructor {α β : Type} (m : Mode) (x : Input) (e : Provider) (pk : Buffer)
    (ha hb : Bool) (a : Option α) (b : Option β)
    (outcome : (construct m x e pk ha a).handle.isSome =
      (construct m x e pk hb b).handle.isSome) :
    observe m x e pk ha a = observe m x e pk hb b := by
  have accepted {γ : Type} (ok : Bool) (state : Option γ) :
      (construct m x e pk ok state).handle.isSome =
        (eligible m x e && (ok && state.isSome)) := by
    rw [constructEq]
    cases state <;> cases eligible m x e <;> cases ok <;> rfl
  rw [accepted,accepted] at outcome
  have same := reached m x e (ha && a.isSome) (hb && b.isSome)
    (fun h => by simpa only [h,Bool.true_and] using outcome)
  have budget {γ : Type} (v : Bool) (state : Option γ) :
      ((construct m x e pk v state).handle.map Handle.left) =
        (if eligible m x e && (v && state.isSome) then some x.budget else none) := by
    rw [constructEq]
    cases state <;> cases eligible m x e <;> cases v <;> rfl
  simp only [observe]
  rw [budget,budget,same]
  simp only [constructEq,Bool.and_assoc,outcome]

theorem signedHistory {m : Mode} {i : Wire.ProfileId} {n : Nat}
    {msg : Seeded.Bytes (Recovery.capacity m i)} {pk : Buffer}
    {f g : Caller.Trial n} {p q : Buffer → Prop}
    (a : Caller.Correct m i msg pk f p) (b : Caller.Correct m i msg pk g q)
    (x y : Nat → Caller.Draw n) (start left cap : Nat)
    (same : ∀ j, j < (Caller.sign m i msg pk f x true true start left cap).used →
      Caller.Compatible m i msg pk f g (x (start+j)) (y (start+j))) :
    let input := Caller.input m i msg true true
    let l := Caller.sign m i msg pk f x true true start left cap
    let r := Caller.sign m i msg pk g y true true start left cap
    l.used = r.used ∧ l.left = r.left ∧ l.status = r.status ∧
      Caller.history m i msg pk f x start l.used = Caller.history m i msg pk g y start r.used ∧
      Work.calls m input (Caller.tape m i msg pk f x) start left cap =
      Work.calls m input (Caller.tape m i msg pk g y) start left cap := by
  obtain ⟨used,remaining,status,history⟩ := Caller.paired a b x y start left cap same
  exact ⟨used,remaining,status,history,Work.paired _ _ _ _ _ _ _ used status⟩

#print axioms reached
#print axioms sameConstructor
#print axioms signedHistory
end LatticePost.Reference.CSource.Lifetime
