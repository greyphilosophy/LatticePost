import KeyValidation
import ByteJobs

/-! The mode 65 verifier reads the supplied seed and rounded public
    coefficients. Its input does not require the stored secret witness. -/
namespace LatticePost.Reference.Key.Import65
open Signer QuantumForgery Wide.ForgeryGame
open Stream (Byte)
open Seeded (Bytes)
open PointMass (Matrix)
noncomputable section

def rel (a : Matrix) : Relation mode65 := Recovery.sampleRelation a

def topBytes (pub : List Byte) : Ordinary.Public :=
  fields 10 1536 (Wire.front 1920 (pub.drop 32))

theorem readPK (rho : Seeded.Seed) (t : Ordinary.Public) :
    topBytes (Wire.publicBytes rho t) = t := by
  rw [topBytes,Wire.publicBytes,Wire.octetListEq,Wire.afterPrefix,Wire.wholePrefix]
  exact unpack (w := 10) (b := 1920) (n := 1536) (by unfold Bits.supported; decide) rfl t

theorem installedPK (a : Matrix) (src : Wire.Source) (sk pub : List Byte)
    (ok : accepted src (rel a) sk pub) :
    pub = Wire.publicBytes (Wire.front 32 pub) (publicKey (witness mode65 sk pub) a) ∧
    topBytes pub = publicKey (witness mode65 sk pub) a := by
  have h : pub = Wire.publicBytes (Wire.front 32 pub) (publicKey (witness mode65 sk pub) a) :=
    (installed _ _ _ _ ok).1
  exact ⟨h,(congrArg topBytes h).trans (readPK _ _)⟩

theorem release (a : Matrix) (src : Wire.Source) (sk pub : List Byte)
    (ok : accepted src (rel a) sk pub) (p : Wire.Payload)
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
  rw [(installedPK _ _ _ _ ok).2]
  exact Mode65.report _ _ _ _ _ _ _ _ _ _ _ _ _ mem sent

#print axioms readPK
#print axioms installedPK
#print axioms release
end
end LatticePost.Reference.Key.Import65
