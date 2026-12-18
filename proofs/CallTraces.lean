import FlowSites

/-! Compose checked procedures with explicit argument and return transfers.
    A frame number denotes one activation. Control may include continuations.
    Transfer into a public slot requires a public source. -/
namespace LatticePost.SourceFlow

structure Frames where
  cert : Nat → Certificate
  registered : ∀ i, cert i ∈ sites

abbrev Bank := Nat → Store

def Related (f : Frames) (x y : Bank) : Prop :=
  ∀ i, Agree (f.cert i) (x i) (y i)

def replace (x : Bank) (i : Nat) (s : Store) : Bank :=
  fun j => if j = i then s else x j

theorem replaceRelated {f : Frames} {x y : Bank} (r : Related f x y)
    {i : Nat} {s t : Store} (a : Agree (f.cert i) s t) :
    Related f (replace x i s) (replace y i t) := by
  intro j
  by_cases h : j = i
  · subst j; simpa [replace] using a
  · simp only [replace, if_neg h]
    exact r j

inductive Action (f : Frames)
  | execute (i : Nat) (op : Op) (checkedRule : op.rule ∈ (f.cert i).rules)
  | transfer (fromFrame fromSlot toFrame toSlot target : Nat)
      (safeCopy : publicSlot (f.cert toFrame) toSlot = true →
                  publicSlot (f.cert fromFrame) fromSlot = true)

structure Step where
  obs : Option Nat
  next : Nat
  bank : Bank

def advance {f : Frames} (x : Bank) (event secret : Nat) : Action f → Step
  | .execute i op _ =>
    let obs := op.output (x i) event
    ⟨obs, op.next obs, replace x i (op.update (x i) event secret)⟩
  | .transfer i a j b pc _ =>
    ⟨none, pc, replace x j (fun k => if k = b then x i a else x j k)⟩

theorem paired {f : Frames} {x y : Bank} (rel : Related f x y)
    (e u v : Nat) (act : Action f) :
    let a := advance x e u act
    let b := advance y e v act
    a.obs = b.obs ∧ a.next = b.next ∧ Related f a.bank b.bank := by
  cases act with
  | execute i op h =>
    have hi := allChecked _ (f.registered i)
    obtain ⟨eq,update⟩ := oneStep _ hi op h _ _ (rel i) e u v
    exact ⟨eq, congrArg op.next eq, replaceRelated rel update⟩
  | transfer i a j b dest safeCopy =>
    refine ⟨rfl, rfl, replaceRelated rel ?_⟩
    intro k hk
    by_cases h : k = b
    · subst k
      simp only
      exact rel i a (safeCopy hk)
    · simp only [if_neg h]
      exact rel j k hk

def traces {f : Frames} (program : Nat → Option (Action f)) (env sec : Store) :
    Nat → Nat → Bank → List (Nat × Option Nat)
  | 0, _, _ => []
  | n+1, pc, x =>
    match program pc with
    | none => []
    | some act =>
      let s := advance x (env 0) (sec 0) act
      (pc,s.obs) :: traces program (fun i => env (i+1)) (fun i => sec (i+1))
        n s.next s.bank

theorem composedPrefixes {f : Frames} (program : Nat → Option (Action f)) (fuel pc : Nat)
    (env left right : Store) (x y : Bank) (rel : Related f x y) :
    traces program env left fuel pc x = traces program env right fuel pc y := by
  induction fuel generalizing pc env left right x y with
  | zero => rfl
  | succ n ih =>
    cases h : program pc with
    | none => simp [traces,h]
    | some act =>
      obtain ⟨obs,ctrl,banks⟩ := paired rel (env 0) (left 0) (right 0) act
      simp only [traces, h, obs, ctrl]
      exact congrArg (List.cons _) (ih _ _ _ _ _ _ banks)

#print axioms paired
#print axioms composedPrefixes
end LatticePost.SourceFlow
