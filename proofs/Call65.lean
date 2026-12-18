import Packed65
import HonestVerification
import SignerCount

/-! Successful mode 65 releases from any sequential budget recover the
    intended payload and pass the separate ordinary verifier. -/
namespace LatticePost.Reference.Mode65
open PointMass Transform ClassicalGame Classical Bounds QuantumForgery Wide.ForgeryGame
open Stream (Byte RandomMask)
noncomputable section
set_option maxHeartbeats 1400000

variable (a : Matrix) (x : Witness) (rho : Seeded.Seed) (src : Wire.Source)
  (p : Wire.Payload)

def draw (words : RandomMask) : Signer.Event Signature :=
  trial a (Recovery.secrets x) src (Wire.publicBytes rho (publicKey x a)) p words

def correct (s : Signature) :=
  (serialize s).length = 3309 ∧
  recover (Wire.code p.idx) (serialize s) = some (p,s) ∧
  ∃ test : Check,
    RoundedBridge.byteJudge src rho a (publicKey x a)
      (some (Wire.framed p,serialize s)) = some test ∧
    test.accept (Wire.rawH src test.input) = true

theorem honest (words : RandomMask) (s : Signature)
    (ok : draw a x rho src p words = some (some s)) :
    correct a x rho src p s := by
  rw [draw,trialEq] at ok
  split at ok
  · simp only [model] at ok
    split at ok
    · cases ok
    · have accepted := Option.some.inj ok
      let d := bundle p.idx words
      have h := Audit.honestPacket a x rho src p d s accepted
      simp only [correct,recoverEq,serializeEq]
      exact ⟨h.1,h.2.1,Audit.honestByteJudge a x rho src p d s accepted⟩
  · cases ok

theorem call (tape : Nat → RandomMask) (j left cap : Nat) (valid ready : Bool)
    (s : Signature)
    (ok : (Signer.call valid ready (draw a x rho src p ∘ tape) j left cap).status =
      .sent s) :
    correct a x rho src p s := by
  obtain ⟨k,_,_,_,hit⟩ := Signer.release _ ok
  simp only [Function.comp_apply] at hit
  exact honest a x rho src p (tape (j+k)) s hit

#print axioms honest
#print axioms call
end
end LatticePost.Reference.Mode65
