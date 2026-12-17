import WireHint

/-! A canonical byte parser and the exact predicate for a message-free submission. -/
namespace LatticePost.Wire
open Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

def packSig (s : Signature) : List Byte :=
  List.ofFn s.1 ++ (octetList 3200 (fields s.2.1) ++ packHint s.2.2)

def unpackSig (xs : List Byte) : Signature :=
  let body := xs.drop 48
  let v := value (front 3200 body)
  let z := emit 1048576 (by decide) 1280 v
  (front 48 xs,fun i => 524288 - (z i).val,unpackHint (body.drop 3200))

theorem unpackFields (xs : List Byte) :
    unpackSig xs = (front 48 xs,unpackZ (front 3200 (xs.drop 48)),unpackHint ((xs.drop 48).drop 3200)) :=
  rfl

def allowed (s : Signature) :=
  Forgery.ResponseBound s.2.1 ∧ (digits 1536).xs.countP s.2.2 ≤ 55

def inRange (s : Signature) : Bool :=
  decide (∀ j, -524091 ≤ s.2.1 j ∧ s.2.1 j ≤ 524091) &&
    decide ((pool s.2.2 6).length ≤ 55)

theorem rangeIff (s : Signature) : inRange s = true ↔ allowed s := by
  simp only [inRange,allowed,Forgery.ResponseBound,Bool.and_eq_true,decide_eq_true_eq,weight]

theorem sigSize (s : Signature) (ok : allowed s) : (packSig s).length = 3309 := by
  have h : (pool s.2.2 6).length ≤ 55 := by rw [weight]; exact ok.2
  rw [packSig,octetListEq,List.length_append,List.length_append,List.length_ofFn,List.length_ofFn,hintSize _ h]

theorem sigRound (s : Signature) (ok : allowed s) : unpackSig (packSig s) = s := by
  have h : (pool s.2.2 6).length ≤ 55 := by rw [weight]; exact ok.2
  have hz := zRound _ ok.1
  unfold packZ at hz
  simp only [packSig,octetListEq,unpackFields,readPrefix,afterPrefix,hz,hintRound _ h]

def parseSig (xs : List Byte) : Option Signature :=
  if xs.length = 3309 then
    let s := unpackSig xs
    if inRange s ∧ packSig s = xs then some s else none
  else none

theorem parseSigIff (xs : List Byte) (s : Signature) :
    parseSig xs = some s ↔ allowed s ∧ packSig s = xs := by
  constructor
  · intro eq
    unfold parseSig at eq
    split at eq
    · dsimp only at eq
      split at eq
      · rename_i ok
        cases eq
        exact ⟨(rangeIff _).mp ok.1,ok.2⟩
      · cases eq
    · cases eq
  · rintro ⟨ok,rfl⟩
    simp only [parseSig,sigSize s ok,if_true,sigRound s ok,(rangeIff s).mpr ok,and_self]

/-- Parsing and recovering a candidate payload do not authenticate it.
    The ordinary verification check is still required. -/
def submission (tag : Byte) (xs : List Byte) : Option (Payload × Signature) := do
  let i ← profile tag
  let s ← parseSig xs
  let msg ← recoverZ i s.2.1
  return (msg,s)

theorem submissionIff (tag : Byte) (xs : List Byte) (p : Payload) (s : Signature) :
    submission tag xs = some (p,s) ↔
      code p.idx = tag ∧ allowed s ∧ packSig s = xs ∧ inside (asFrame p) s.2.1 := by
  constructor
  · intro eq
    cases a : profile tag with
    | none => simp only [submission,a,Option.bind_eq_bind,Option.bind] at eq; cases eq
    | some i =>
      cases b : parseSig xs with
      | none => simp only [submission,a,b,Option.bind_eq_bind,Option.bind] at eq; cases eq
      | some sig =>
        cases c : recoverZ i sig.2.1 with
        | none => simp only [submission,a,b,c,Option.bind_eq_bind,Option.bind] at eq; cases eq
        | some msg =>
          simp only [submission,a,b,c,Option.bind_eq_bind,Option.bind,Option.pure_def] at eq
          cases eq
          obtain ⟨same,box⟩ := (recoverIff _ _ _).mp c
          exact ⟨same.symm ▸ (profileOnly _ _).mp a,((parseSigIff _ _).mp b).1,
            ((parseSigIff _ _).mp b).2,box⟩
  · rintro ⟨a,ok,eq,box⟩
    have hs := (parseSigIff xs s).mpr ⟨ok,eq⟩
    have hz := (recoverIff p.idx s.2.1 p).mpr ⟨rfl,box⟩
    simp only [submission,(profileOnly tag p.idx).mpr a,hs,hz,Option.bind_eq_bind,Option.bind,
      Option.pure_def]

#print axioms rangeIff
#print axioms sigSize
#print axioms sigRound
#print axioms parseSigIff
#print axioms submissionIff
end
end LatticePost.Wire
