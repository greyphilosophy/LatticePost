import WireInput

/-! Total dispatch of arbitrary raw queries. Each unrecognized pair has its own tape. -/
namespace LatticePost.Wire
open Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

def parseRole (x : Raw) : Option Role := do
  let a ← candidate x
  if render a = x then some a else none

theorem parseRender (a : Role) : parseRole (render a) = some a := by
  simp [parseRole,candidateRound]

theorem parseIff (x : Raw) (a : Role) : parseRole x = some a ↔ render a = x := by
  constructor
  · intro h
    cases e : candidate x with
    | none => simp [parseRole,e] at h
    | some r =>
      simp only [parseRole,e,Option.bind_eq_bind,Option.bind] at h
      split at h
      · cases h; assumption
      · cases h
  · intro h; rw [← h,parseRender]

theorem disjoint {a b : Role} (eq : render a = render b) : a = b := by
  have h := congrArg parseRole eq
  rw [parseRender,parseRender] at h
  exact Option.some.inj h

def dispatch (x : Raw) : Address :=
  match parseRole x with
  | none => .other x.1 x.2
  | some a => typed a

/-- Noncanonical symbolic message words have no byte representation. -/
def encodeAddress : Address → Option Raw
  | .root xi => some (render (.root xi))
  | .matrix rho i => some (render (.matrix rho i))
  | .short s i => some (render (.short s i))
  | .challenge x => some (render (.challenge x))
  | .ball v => some (render (.ball v))
  | .keyHash rho p => some (render (.keyHash rho p))
  | .message tr m => (recover m).map fun p => render (.message tr p)
  | .other f xs => some (f,xs)

theorem encodeTyped (a : Role) : encodeAddress (typed a) = some (render a) := by
  cases a with
  | message tr p =>
    change Option.map (fun z => render (.message tr z)) (recover (asFrame p)) = _
    rw [payloadRound]
    rfl
  | _ => rfl

theorem dispatchRender (a : Role) : dispatch (render a) = typed a := by
  simp only [dispatch,parseRender]

theorem encodeDispatch (x : Raw) : encodeAddress (dispatch x) = some x := by
  unfold dispatch
  cases h : parseRole x with
  | none => rfl
  | some a => exact (encodeTyped a).trans (congrArg some ((parseIff x a).mp h))

theorem dispatchInj {x y : Raw} (eq : dispatch x = dispatch y) : x = y := by
  have h := congrArg encodeAddress eq
  rw [encodeDispatch,encodeDispatch] at h
  exact Option.some.inj h

theorem protectedIff (x : Raw) (a : Role) : dispatch x = typed a ↔ x = render a :=
  ⟨fun h => dispatchInj (h.trans (dispatchRender a).symm),
    fun h => h.symm ▸ dispatchRender a⟩

theorem otherIff (x : Raw) :
    dispatch x = .other x.1 x.2 ↔ ∀ a : Role, render a ≠ x := by
  constructor
  · intro h a eq
    rw [← eq,dispatchRender] at h
    cases a <;> cases h
  · intro h
    unfold dispatch
    cases e : parseRole x with
    | none => rfl
    | some a => exact False.elim (h a ((parseIff x a).mp e))

abbrev Request := Raw × Nat
def route (x : Request) : RequestX := (dispatch x.1,x.2)

def response (f : Address → Stream.Tape) (x : Request) := query f (route x)

theorem shared (f : Address → Stream.Tape) (a : Role) (n : Nat) :
    response f (render a,n) = Stream.take (f (typed a)) n := by
  simp only [response,route,query,dispatchRender]

theorem unrelated (f : Address → Stream.Tape) (x : Raw) (n : Nat)
    (outside : ∀ a : Role, render a ≠ x) :
    response f (x,n) = Stream.take (f (.other x.1 x.2)) n := by
  simp only [response,route,query,(otherIff x).mpr outside]

theorem lengthConsistent (f : Address → Stream.Tape) (x : Raw) (a b : Nat) (le : a ≤ b) :
    (response f (x,b)).take a = response f (x,a) := by
  apply List.ext_getElem
  · simp only [response,route,query,Stream.take,List.length_take,List.length_ofFn]
    omega
  · intro i h h'
    simp only [List.getElem_take,response,route,query,Stream.take,List.getElem_ofFn,first]

#print axioms parseIff
#print axioms disjoint
#print axioms dispatchRender
#print axioms encodeDispatch
#print axioms dispatchInj
#print axioms protectedIff
#print axioms otherIff
#print axioms shared
#print axioms unrelated
#print axioms lengthConsistent
end
end LatticePost.Wire
