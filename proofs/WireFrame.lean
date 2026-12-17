import WireRadix

/-! The 33 payload widths, public profile tags and canonical symbol words. -/
namespace LatticePost.Wire
open Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

abbrev ProfileId := Wide.Index
def radix (i : ProfileId) := 2 * Wide.halfRadix i

def capacity (i : ProfileId) : Nat :=
  [160,320,413,480,531,573,609,640,667,691,713,733,752,769,785,800,813,827,
   839,851,862,873,883,893,903,912,920,929,937,945,952,960,1440].getD i.val 0

def code (i : ProfileId) : Byte :=
  if i.val < 2 then ⟨i.val+1,by omega⟩
  else if i.val = 32 then 255 else ⟨2*(i.val+1),by omega⟩

def profile (x : Byte) : Option ProfileId :=
  let j := if x.val ≤ 2 then x.val-1 else if x.val = 255 then 32 else x.val/2-1
  if h : j < 33 then
    let i : ProfileId := ⟨j,h⟩
    if code i = x then some i else none
  else none

theorem profileCode : ∀ i, profile (code i) = some i := by decide +kernel

theorem profileOnly (x : Byte) (i : ProfileId) : profile x = some i ↔ code i = x := by
  constructor
  · intro h
    unfold profile at h
    dsimp only at h
    generalize (if x.val ≤ 2 then x.val-1 else if x.val = 255 then 32 else x.val/2-1) = j at h
    split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h
  · intro h; rw [← h,profileCode]

theorem radixPos : ∀ i, 0 < radix i := by decide +kernel
theorem capacities : ∀ i, 256^(capacity i) ≤ (radix i)^1280 ∧
    (radix i)^1280 < 256^(capacity i+1) := by decide +kernel

structure Payload where
  idx : ProfileId
  data : Bytes (capacity idx)

def asFrame (p : Payload) : Frame :=
  ⟨p.idx,emit (radix p.idx) (radixPos p.idx) 1280 (value p.data)⟩

def canonical (m : Frame) := value m.word < 256^(capacity m.idx)

def recover (m : Frame) : Option Payload :=
  if value m.word < 256^(capacity m.idx) then
    some ⟨m.idx,emit 256 (by decide) (capacity m.idx) (value m.word)⟩
  else none

theorem frameValue (p : Payload) : value (asFrame p).word = value p.data :=
  readEmit (radixPos p.idx) _ (Nat.lt_of_lt_of_le (valueBound p.data) (capacities p.idx).1)

theorem payloadRound (p : Payload) : recover (asFrame p) = some p := by
  rw [recover,frameValue]
  have ok : value p.data < 256^(capacity (asFrame p).idx) := valueBound _
  rw [if_pos ok,emitRead]
  rfl

theorem accepted (m : Frame) (p : Payload) : recover m = some p ↔ asFrame p = m := by
  constructor
  · intro h
    unfold recover at h
    split at h
    · rename_i ok
      cases h
      simp only [asFrame,readEmit _ _ ok,emitRead]
    · cases h
  · intro h; rw [← h,payloadRound]

theorem canonicalOnly (m : Frame) : recover m = none ↔ ¬canonical m := by
  unfold recover canonical
  split <;> simp_all

theorem frameInj {p q : Payload} (eq : asFrame p = asFrame q) : p = q := by
  have h := congrArg recover eq
  rw [payloadRound,payloadRound] at h
  exact Option.some.inj h

/-- The C string's terminating zero is part of the signed data. -/
def label : List Byte :=
  ("Test only / ML-DSA-65 recovery / v1".toList.map fun c => Fin.ofNat 256 c.toNat) ++ [0]

def framed (p : Payload) := label ++ code p.idx :: List.ofFn p.data
def messageBytes (tr : Digest) (p : Payload) := List.ofFn tr ++ [0,0] ++ framed p

theorem labelSize : label.length = 36 := by decide +kernel

theorem messageSize (tr : Digest) (p : Payload) :
    (messageBytes tr p).length = 103 + capacity p.idx := by
  simp only [messageBytes,framed,List.length_append,List.length_cons,List.length_nil,
    List.length_ofFn,labelSize]
  omega

theorem lengths : ∀ i, 66 < 103 + capacity i ∧ 103 + capacity i ≠ 832 ∧
    103 + capacity i < 1952 := by decide +kernel

#print axioms profileCode
#print axioms profileOnly
#print axioms capacities
#print axioms payloadRound
#print axioms accepted
#print axioms canonicalOnly
#print axioms frameInj
#print axioms labelSize
#print axioms messageSize
#print axioms lengths
end
end LatticePost.Wire
