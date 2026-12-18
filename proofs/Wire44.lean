import Attempt44
import Recall44
import WireHint

/-! ML-DSA-44 signatures, with canonical hint encoding. A successful
    response recovers the signed frame using the actual public decoder. -/
namespace LatticePost.Sign44
open PointMass Seeded Stream
open Wire (front readPrefix afterPrefix)
set_option exponentiation.threshold 42000

def allowed (s : Signature) : Prop :=
  (∀ j, -130993 ≤ s.2.1 j ∧ s.2.1 j ≤ 130993) ∧
    (digits 1024).xs.countP s.2.2 ≤ 80

def packSig (s : Signature) : List Byte :=
  List.ofFn s.1 ++ (Wire.octetList 2304 (Codec44.fields s.2.1) ++
    Wire.Sparse.packHint (rows := 4) 80 s.2.2)

def unpackSig (xs : List Byte) : Signature :=
  let body := xs.drop 32
  let v := Wire.value (front 2304 body)
  let z := Wire.emit 262144 (by decide) 1024 v
  (front 32 xs, fun j => 131072 - (z j).val,
    Wire.Sparse.unpackHint (rows := 4) 80 (body.drop 2304))

theorem packFields (s : Signature) :
    packSig s = List.ofFn s.1 ++ (List.ofFn (Codec44.pack s.2.1) ++
      Wire.Sparse.packHint (rows := 4) 80 s.2.2) := rfl

theorem unpackFields (xs : List Byte) :
    unpackSig xs = (front 32 xs,Codec44.unpack (front 2304 (xs.drop 32)),
      Wire.Sparse.unpackHint (rows := 4) 80 ((xs.drop 32).drop 2304)) := rfl

def inRange (s : Signature) : Bool :=
  decide (∀ j, -130993 ≤ s.2.1 j ∧ s.2.1 j ≤ 130993) &&
    decide ((Wire.Sparse.pool (rows := 4) s.2.2 4).length ≤ 80)

def parseSig (xs : List Byte) : Option Signature :=
  if xs.length = 2420 then
    let s := unpackSig xs
    if inRange s ∧ packSig s = xs then some s else none
  else none

theorem rangeIff (s : Signature) : inRange s = true ↔ allowed s := by
  simp only [inRange,allowed,Bool.and_eq_true,decide_eq_true_eq,Wire.Sparse.weight]

theorem hintLimit (s : Signature) (ok : allowed s) :
    (Wire.Sparse.pool (rows := 4) s.2.2 4).length ≤ 80 := by
  rw [Wire.Sparse.weight]
  exact ok.2

theorem sigSize (s : Signature) (ok : allowed s) : (packSig s).length = 2420 := by
  rw [packFields,List.length_append,List.length_append,List.length_ofFn,List.length_ofFn,
    Wire.Sparse.hintSize _ (hintLimit s ok)]

theorem sigRound (s : Signature) (ok : allowed s) : unpackSig (packSig s) = s := by
  simp only [unpackFields,packFields,readPrefix,afterPrefix,Codec44.roundTrip _ ok.1,
    Wire.Sparse.hintRound _ (by decide : 80 < 256) (hintLimit s ok)]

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

theorem acceptedAllowed {a : Matrix} {sk : Secrets} {f : Expand} {lo : Vector}
    {w : Nat} {x : Mask (w + 156)} {v : Seeds} {s : Signature}
    (ok : check a sk f lo x v = some s) : allowed s := by
  simp only [check,after] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i passed
  cases ok
  exact ⟨passed.2,passed.1.2.2⟩

private theorem someBind {A B : Type} {x : Option A} {v : A}
    (h : x = some v) (f : A → Option B) : (x >>= f) = f v := by rw [h]; rfl

private theorem decodeBody (i : Wire.ProfileId) (xs : List Byte) (size : xs.length = 2420)
    (msg : Bytes (Codec44.capacity i))
    (recovers : Codec44.recover i (front 2304 (xs.drop 32)) = some msg) :
    Recall44.decode (Wire.code i, xs) = some (List.ofFn msg) := by
  have good : (guard (xs.length = 2420) : Option Unit) = some () := by
    simp [guard,size]
  unfold Recall44.decode
  rw [someBind good, someBind (Wire.profileCode i), someBind recovers]
  rfl

theorem packetRound (a : Matrix) (sk : Secrets) (f : Expand)
    (i : Wire.ProfileId) (msg : Bytes (Codec44.capacity i))
    (x : Mask (Codec44.width i + 156)) (v : Seeds) (s : Signature)
    (ok : check a sk f (lower i msg) x v = some s) :
    Recall44.decode (Wire.code i, packSig s) = some (List.ofFn msg) := by
  refine decodeBody i (packSig s) (sigSize s (acceptedAllowed ok)) msg ?_
  rw [packFields,afterPrefix,readPrefix]
  exact acceptedRecovery a sk f i msg x v s ok

#print axioms sigSize
#print axioms parseSigIff
#print axioms packetRound
end LatticePost.Sign44
