import PolyAttempt
import SourceSample

/-! A single call on a byte tape and payload. The array sampler publishes
    its offsets only on success. A failed draw has no candidate, even
    though the C routine may still compute on its discarded buffers. -/
namespace LatticePost.Reference.CSource.Polynomial
open Recovery (Buffer)
open Seeded (Bytes)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def offsets44 (i : Wire.ProfileId) (b : Bytes 4276) : Option (Sign44.Mask (Sign44.source i)) :=
  (CSource.sampleBytes 1024 45 (Sign44.source i) b).map fun xs j =>
    ⟨xs[j.val]?.getD 0 % Sign44.source i,Nat.mod_lt _ (Sign44.positive i)⟩

def offsets65 (i : Wire.ProfileId) (b : Bytes 5300) : Option (PointMass.Mask (Wide.source i)) :=
  (CSource.sampleBytes 1280 45 (Wide.source i) b).map fun xs j =>
    ⟨xs[j.val]?.getD 0 % Wide.source i,Nat.mod_lt _ (Wide.positive i)⟩

theorem offsets44Eq (i : Wire.ProfileId) (b : Bytes 4276) :
    offsets44 i b = Sign44.Machine.offsets i (InputWords.read b) := by
  have bounds : ∀ j, 1 < Sign44.source j ∧ Sign44.source j < base32 := by decide +kernel
  rw [offsets44,sampleBytesEq (bounds i).1 (bounds i).2 (by decide)]
  rfl

theorem offsets65Eq (i : Wire.ProfileId) (b : Bytes 5300) :
    offsets65 i b = Reference.Mode65.offsets i (InputWords.read b) := by
  have bounds : ∀ j, 1 < Wide.source j ∧ Wide.source j < base32 := by decide +kernel
  rw [offsets65,sampleBytesEq (bounds i).1 (bounds i).2 (by decide),
    Reference.Mode65.offsets,ScanArray.sampleEq (Wide.positive i)]

theorem challenge44Eq (src : Wire.Source) (v : Sign44.Seeds) :
    BallArray.sample 39 217 (src (false,List.ofFn v)) = Sign44.Machine.challenge src v := by
  rw [BallArray.mode44,Sign44.Machine.challengeEq]
  rfl

def fromBytes44 (a : Sign44.Matrix) (sk : Sign44.Secrets) (src : Wire.Source) (pk : Buffer)
    (i : Wire.ProfileId) (msg : Bytes (Codec44.capacity i)) (t : Sign44.Full) (b : Bytes 4276) :=
  (offsets44 i b).bind fun x =>
    let lo := (Candidate.prepare .small i msg).2
    let y := draw44 lo x
    let v := seed44 src (Sign44.digestBytes src pk (Sign44.framed i msg)) a y
    (BallArray.sample 39 217 (src (false,List.ofFn v))).map fun c =>
      let q := coefficients44 a sk t y c
      output (List.ofFn v) (HintLoop.finish .small (Codec44.width i) lo q.z q.r q.v)

def fromBytes65 (a : PointMass.Matrix) (sk : ClassicalGame.Secrets) (src : Wire.Source)
    (pk : Buffer) (p : Wire.Payload) (t : ClassicalGame.Full) (b : Bytes 5300) :=
  (offsets65 p.idx b).bind fun x =>
    let lo := (Candidate.prepare .large p.idx p.data).2
    let y := draw65 lo x
    let v := seed65 src (Wire.rawDigest src pk p) a y
    (BallArray.sample 49 207 (Wire.rawBall src v)).map fun c =>
      let q := coefficients65 a sk t y c
      output (List.ofFn v) (HintLoop.finish .large (Wide.width p.idx) lo q.z q.r q.v)

theorem join44 (a : Sign44.Matrix) (sk : Sign44.Secrets) (src : Wire.Source) (pk : Buffer)
    (i : Wire.ProfileId) (msg : Bytes (Codec44.capacity i)) (t : Sign44.Full) (b : Bytes 4276) :
    fromBytes44 a sk src pk i msg t b = attempt44 a sk src pk i msg t (InputWords.read b) := by
  simp only [fromBytes44,offsets44Eq,(Candidate.prepare44 i msg).2,challenge44Eq]
  rfl

theorem join65 (a : PointMass.Matrix) (sk : ClassicalGame.Secrets) (src : Wire.Source)
    (pk : Buffer) (p : Wire.Payload) (t : ClassicalGame.Full) (b : Bytes 5300) :
    fromBytes65 a sk src pk p t b = attempt65 a sk src pk p t (InputWords.read b) := by
  simp only [fromBytes65,offsets65Eq,(Candidate.prepare65 p).2]
  rfl

theorem bytes44Eq (a : Sign44.Matrix) (sk : Sign44.Secrets) (src : Wire.Source) (pk : Buffer)
    (i : Wire.ProfileId) (msg : Bytes (Codec44.capacity i)) (b : Bytes 4276) :
    fromBytes44 a sk src pk i msg (Sign44.relation a sk) b =
    (Sign44.Machine.trial a sk src pk i msg (InputWords.read b)).map
      (encode Sign44.packSig 2388) := by
  rw [join44,attempt44Eq]

theorem bytes65Eq (a : PointMass.Matrix) (sk : ClassicalGame.Secrets) (src : Wire.Source)
    (pk : Buffer) (p : Wire.Payload) (b : Bytes 5300) :
    fromBytes65 a sk src pk p (ClassicalGame.relation a sk) b =
    (Reference.Mode65.trial a sk src pk p (InputWords.read b)).map
      (encode Wire.packSig 3261) := by
  rw [join65,attempt65Eq]

#print axioms bytes44Eq
#print axioms bytes65Eq
end LatticePost.Reference.CSource.Polynomial
