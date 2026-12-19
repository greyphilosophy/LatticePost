import VerifierPrefix

/-! On an actual release the parsed seed has a filled challenge.
    Verification reads the same source without a fallback challenge
    or an external agreement premise. -/
namespace LatticePost.Sign44
open Reference
open Stream (Byte)
open Seeded (Bytes)

def strictOrdinary (a : Matrix) (pk : List Byte) (src : Wire.Source)
    (n : Nat) (pair : Recall44.Ordinary) : Prop :=
  pk.length = 1312 ∧ ∃ s c, parseSig pair.2 = some s ∧
    prefixBall src n s.1 = some c ∧
    s.1 = challengeHash src (digestBytes src pk pair.1,
      publicPoint a (readPK pk).2 c s)

theorem parsedSeed (a : Matrix) (sk : Secrets) (rho : Rho) (src : Wire.Source)
    (i : Profile) (msg : Bytes (Codec44.capacity i)) (x : RandomMask) (s : Signature)
    (hit : Checked.draw a sk rho src i msg x = some (some s)) :
    parseSig (Packed.serialize s) = some s ∧ (ball src s.1).isSome = true := by
  rw [Checked.draw,Checked.trialEq,Packed.trialEq,Machine.trialEq] at hit
  obtain ⟨z,filled,accepted⟩ := released hit
  have seed := (honestPoint _ _ _ _ _ _ _ accepted).1
  refine ⟨(parseSigIff _ _).mpr ⟨acceptedAllowed accepted,(Packed.serializeEq s).symm⟩,?_⟩
  rw [seed]
  exact filled

theorem strictOfFilled (a : Matrix) (pk : List Byte) (src : Wire.Source)
    (n : Nat) (le : 248 ≤ n) (pair : Recall44.Ordinary) (s : Signature)
    (parsed : parseSig pair.2 = some s) (filled : (ball src s.1).isSome = true)
    (ok : ordinary a pk src (extend (prefixBall src n)) pair) :
    strictOrdinary a pk src n pair := by
  obtain ⟨size,s',p,h⟩ := ok
  have eq := Option.some.inj (p.symm.trans parsed)
  subst s'
  cases hv : ball src s.1 with
  | none => rw [hv] at filled; contradiction
  | some c =>
    rw [agrees src le s.1 c hv] at h
    exact ⟨size,s,c,parsed,continued src s.1 c le hv,h⟩

#print axioms parsedSeed
#print axioms strictOfFilled
end LatticePost.Sign44

namespace LatticePost.Reference.Key.Import44
open Sign44 Signer
open Stream (Byte)
open Seeded (Bytes)

theorem verifiedPrefix (a : Matrix) (src : Wire.Source) (sk pub : List Byte)
    (ok : initializeKey (p := 16) 4 rel src sk pub = some a) (i : Wire.ProfileId)
    (msg : Bytes (Codec44.capacity i)) (random : Nat → Bytes 4276)
    (valid ready : Bool) (cap : Nat) (st : State) (qs : List (Job (List Byte)))
    (r : Signer.Result (List Byte)) (xs : List Byte)
    (mem : (byteJob (Checked.draw a (secret sk pub) (Wire.front 32 pub) src i msg)
      Packed.serialize random valid ready cap,r) ∈ reports st qs)
    (sent : r.status = .sent xs) :
    xs.length = 2420 ∧ Packed.recover (Wire.code i,xs) = some (framed i msg,xs) ∧
      ∀ n, 248 ≤ n → strictOrdinary a pub src n (framed i msg,xs) := by
  have test := fun n le => verified a src sk pub ok (Sign44.extend (prefixBall src n))
    i msg (agrees src le) random valid ready cap st qs r xs mem sent
  obtain ⟨len,recov,_⟩ := test 248 (Nat.le_refl _)
  refine ⟨len,recov,?_⟩
  intro n le
  obtain ⟨j,_,s,pack,hit⟩ := provenance _ _ _ _ _ _ _ _ _ _ mem sent
  obtain ⟨parsed,filled⟩ := parsedSeed _ _ _ _ _ _ _ _ hit
  rw [pack] at parsed
  exact strictOfFilled a pub src n le _ s parsed filled (test n le).2.2

#print axioms verifiedPrefix
end LatticePost.Reference.Key.Import44
