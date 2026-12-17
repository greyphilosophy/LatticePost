import OrdinaryBytes
import VerificationPoint

/-! Accepted honest trials use the public verification point, recover the
    intended packet and pass the separate ordinary verifier. -/
namespace LatticePost.Audit
open ClassicalGame PointMass Transform Bounds QuantumForgery Wide.ForgeryGame

private theorem acceptedPoint (a : Matrix) (x : Witness) (f : Expand)
    (m : Wide.Msg) (d : Wide.Bundle) (v : Seeds) (s : Signature)
    (ok : (Wide.honest a (Recovery.secrets x) f).check m d v = some s) :
    s.1 = v ∧ Ordinary.checkPoint a (publicKey x a) f m.mu s = Wide.point a m d := by
  let y := maskAt (w := Wide.width m.idx) m.lo (d m.idx)
  let sk := Recovery.secrets x
  let u := flatten (residual a sk.s2 y (f v))
  simp only [Wide.honest,ClassicalGame.check,after] at ok
  split at ok
  · split at ok
    · rename_i passed
      cases ok
      refine ⟨rfl,?_⟩
      rw [publicKey,← Ordinary.pointEq]
      have he : u = flatten (residual a (Recovery.full (Recovery.sampleRelation a x))
          (respond y sk (f v)) (f v)) := by
        rw [Recovery.fullSample]
        exact congrArg flatten (residualEq a sk y (f v))
      have bound : ∀ j, -261888 < adjust (Recovery.full (Recovery.sampleRelation a x)) (f v) j ∧
          adjust (Recovery.full (Recovery.sampleRelation a x)) (f v) j < 261888 := by
        rw [Recovery.fullSample]
        exact passed.2.1
      have ht := align a (Recovery.sampleRelation a x) _ _ u he bound
      rw [Recovery.fullSample] at ht
      exact congrArg (fun b => (m.mu,b)) (ht.trans (programPoint a sk y (f v) passed.1).symm)
    · cases ok
  · cases ok

/-- A successful attempt using the actual modeled hash of the commitment
    yields the original payload and a signature that passes verification.
    An empty history leaves only the public acceptance conditions in wins. -/
theorem honestPacket (a : Matrix) (x : Witness) (rho : Seeded.Seed) (src : Wire.Source)
    (p : Wire.Payload) (d : Wide.Bundle) (s : Signature)
    (ok : let m := Wire.attemptInput src (Wire.publicBytes rho (publicKey x a)) p
          (Wide.honest a (Recovery.secrets x) (Wire.rawExpand src)).check m d
            (Wire.rawH src (Wide.point a m d)) = some s) :
    (Wire.packSig s).length = 3309 ∧
    Wire.submission (Wire.code p.idx) (Wire.packSig s) = some (p,s) ∧
    Wire.wins a rho (publicKey x a) src [] p s := by
  let m := Wire.attemptInput src (Wire.publicBytes rho (publicKey x a)) p
  let v := Wire.rawH src (Wide.point a m d)
  have wire := Wire.signedRound p a (Recovery.secrets x) (Wire.rawExpand src) m.mu d v s ok
  have rel := Wire.released p a (Recovery.secrets x) (Wire.rawExpand src) m.mu d v s ok
  have pair := acceptedPoint a x (Wire.rawExpand src) m d v s ok
  exact ⟨wire.1,wire.2,by simp [atCommitment],rel.2,rel.1.1,rel.1.2,
    pair.1.trans (congrArg (Wire.rawH src) pair.2.symm)⟩

/-- Feed exactly the signed frame and the packed signature into the
    ordinary byte judge, which does not use the interval decoder. -/
theorem honestByteJudge (a : Matrix) (x : Witness) (rho : Seeded.Seed) (src : Wire.Source)
    (p : Wire.Payload) (d : Wide.Bundle) (s : Signature)
    (ok : let m := Wire.attemptInput src (Wire.publicBytes rho (publicKey x a)) p
          (Wide.honest a (Recovery.secrets x) (Wire.rawExpand src)).check m d
            (Wire.rawH src (Wide.point a m d)) = some s) :
    ∃ test : Check,
      RoundedBridge.byteJudge src rho a (publicKey x a)
        (some (Wire.framed p,Wire.packSig s)) = some test ∧
      test.accept (Wire.rawH src test.input) = true := by
  classical
  have win := (honestPacket a x rho src p d s ok).2.2
  have allowed : Wire.allowed s := ⟨win.2.2.1,win.2.2.2.1⟩
  have parsed := (Wire.parseSigIff (Wire.packSig s) s).mpr ⟨allowed,rfl⟩
  rw [RoundedBridge.byteJudge,parsed,Option.map_some]
  exact ⟨_,rfl,decide_eq_true win.2.2.2.2⟩

#print axioms honestPacket
#print axioms honestByteJudge
end LatticePost.Audit
