import MatrixLoad
import Import44
import Import65

/-! Bind the public seed used by the setup sampler to the public bytes
    used by the key consistency checks and the verifier. -/
namespace LatticePost.Reference.Key
open Stream (Byte)
open Seeded (Bytes)
open Classical
noncomputable section
variable {p cols : Nat} {d : Layout}

def initializeKey (cols : Nat) (expand : PointMass.Tuple (256*p) 8380417 → Relation d)
    (src : Wire.Source) (sk pub : List Byte) :=
  (Setup.matrix p cols src (Wire.front 32 pub)).bind fun a =>
    if accepted src (expand a) sk pub then some a else none

theorem initializeKeyIff (expand : PointMass.Tuple (256*p) 8380417 → Relation d)
    (src : Wire.Source) (sk pub : List Byte) (a : PointMass.Tuple (256*p) 8380417) :
    initializeKey cols expand src sk pub = some a ↔
    Setup.matrix p cols src (Wire.front 32 pub) = some a ∧ accepted src (expand a) sk pub := by
  rw [initializeKey,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨b,h,test⟩
    split at test
    · cases test; exact ⟨h,by assumption⟩
    · cases test
  · rintro ⟨h,test⟩
    exact ⟨a,h,if_pos test⟩

theorem initializeKeyMade (expand : PointMass.Tuple (256*p) 8380417 → Relation d)
    (src : Wire.Source) (rho extra : Bytes 32) (a : PointMass.Tuple (256*p) 8380417)
    (x : Small d) (h : Setup.matrix p cols src rho = some a) :
    initializeKey cols expand src (raw (make src (expand a) rho extra x))
      (publicBytes rho (expand a x)) = some a := by
  rw [initializeKeyIff,acceptedIff]
  refine ⟨?_,rho,extra,x,rfl,rfl⟩
  rw [publicBytes,Wire.readPrefix]
  exact h

#print axioms initializeKeyIff
#print axioms initializeKeyMade
end

namespace Import44
open Sign44 Signer
open Stream (Byte)
open Seeded (Bytes)

theorem verified (a : Matrix) (src : Wire.Source) (sk pub : List Byte)
    (ok : initializeKey (p := 16) 4 rel src sk pub = some a) (f : Expand) (i : Wire.ProfileId)
    (msg : Bytes (Codec44.capacity i)) (agrees : ∀ v c, ball src v = some c → f v = c)
    (random : Nat → Bytes 4276) (valid ready : Bool) (cap : Nat)
    (st : State) (qs : List (Job (List Byte))) (r : Signer.Result (List Byte)) (xs : List Byte)
    (mem : (byteJob (Checked.draw a (secret sk pub) (Wire.front 32 pub) src i msg)
      Packed.serialize random valid ready cap,r) ∈ reports st qs)
    (sent : r.status = .sent xs) :
    xs.length = 2420 ∧ Packed.recover (Wire.code i,xs) = some (framed i msg,xs) ∧
      ordinary a pub src f (framed i msg,xs) := by
  have key := ((initializeKeyIff _ _ _ _ _).mp ok).2
  exact release a src sk pub key f i msg agrees random valid ready cap st qs r xs mem sent

#print axioms verified
end Import44

namespace Import65
open Signer QuantumForgery Wide.ForgeryGame
open Stream (Byte)
open Seeded (Bytes)
open PointMass (Matrix)

theorem verified (a : Matrix) (src : Wire.Source) (sk pub : List Byte)
    (ok : initializeKey (p := 30) 5 rel src sk pub = some a) (p : Wire.Payload)
    (random : Nat → Bytes 5300) (valid ready : Bool) (cap : Nat)
    (st : State) (qs : List (Job (List Byte))) (r : Result (List Byte)) (xs : List Byte)
    (mem : (byteJob (Mode65.draw a (witness mode65 sk pub) (Wire.front 32 pub) src p)
      Mode65.serialize random valid ready cap,r) ∈ reports st qs)
    (sent : r.status = .sent xs) :
    xs.length = 3309 ∧
    (∃ s, Mode65.recover (Wire.code p.idx) xs = some (p,s)) ∧
    ∃ test : Check,
      RoundedBridge.byteJudge src (Wire.front 32 pub) a (topBytes pub)
        (some (Wire.framed p,xs)) = some test ∧
      test.accept (Wire.rawH src test.input) = true := by
  have key := ((initializeKeyIff _ _ _ _ _).mp ok).2
  exact release a src sk pub key p random valid ready cap st qs r xs mem sent

#print axioms verified
end Import65

end LatticePost.Reference.Key
