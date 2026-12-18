import PolyCommit

/-! Compare observations of a single trial with the earlier machine
    models. A short sample is a fatal result. For ordinary failure we compare
    only the cleared suffix. Success includes the challenge seed. -/
namespace LatticePost.Reference.CSource.Polynomial
open Transform (Poly)
open Recovery (Buffer)
open Seeded (Bytes)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def encode {α : Type} (pack : α → Buffer) (size : Nat) : Option α → Bool × Buffer
  | none => (false,List.replicate size 0)
  | some s => (true,pack s)

def output (seed : Buffer) (out : Bool × Buffer) :=
  (out.1,if out.1 then seed ++ out.2 else out.2)

theorem outputSuccess {s b : Buffer} {out : Bool × Buffer} (ok : out.1 = true)
    (same : s ++ out.2 = b) : output s out = (true,b) := by
  rw [output,if_pos ok,ok,same]

section Attempt44
variable (a : Sign44.Matrix) (sk : Sign44.Secrets) (src : Wire.Source) (pk : Buffer)
    (i : Wire.ProfileId) (msg : Bytes (Codec44.capacity i))

theorem output44Eq (x : Sign44.Mask (Sign44.source i)) (v : Sign44.Seeds) (c : Poly) :
    output (List.ofFn v) (finish44 a sk (Sign44.relation a sk) i msg x c) =
    encode Sign44.packSig 2388 (Sign44.Machine.finish a sk (Sign44.relation a sk) (Codec44.width i)
      (Sign44.lower i msg) (draw44 (Sign44.lower i msg) x) v c) := by
  let q := trial44 a sk (Sign44.relation a sk) i msg x c
  have h := HintLoop.mode44 (inputs44 a sk (Sign44.relation a sk) i msg x c) v
  have eq : Reference.finish44 (Codec44.width i) (Sign44.lower i msg) q.z q.r q.v v =
      Sign44.Machine.finish a sk (Sign44.relation a sk) (Codec44.width i)
        (Sign44.lower i msg) (draw44 (Sign44.lower i msg) x) v c := by
    unfold q trial44
    rw [coefficients44Eq _ _ _ _ _ (bound44 i msg x)]
    rfl
  rw [← eq]
  dsimp only at h
  split at h <;> rename_i e
  · rw [show finish44 a sk (Sign44.relation a sk) i msg x c = _ from h,e]
    rfl
  · rw [e,encode]
    exact outputSuccess h.1 h.2

def attempt44 (t : Sign44.Full) (tape : Sign44.RandomMask) : Option (Bool × Buffer) :=
  (Sign44.Machine.offsets i tape).bind fun x =>
    let y := draw44 (Sign44.lower i msg) x
    let v := seed44 src (Sign44.digestBytes src pk (Sign44.framed i msg)) a y
    (Sign44.Machine.challenge src v).map fun c =>
      output (List.ofFn v) (finish44 a sk t i msg x c)

theorem attempt44Eq (tape : Sign44.RandomMask) :
    attempt44 a sk src pk i msg (Sign44.relation a sk) tape =
    (Sign44.Machine.trial a sk src pk i msg tape).map (encode Sign44.packSig 2388) := by
  unfold attempt44 Sign44.Machine.trial
  cases Sign44.Machine.offsets i tape with
  | none => rfl
  | some x =>
    simp only [Option.bind_some,Sign44.Machine.seedAt,
      seed44Eq _ _ _ _ (bound44 i msg x),Option.map_map,Function.comp_def,
      output44Eq]
    rfl

#print axioms attempt44Eq
end Attempt44

section Attempt65
variable (a : PointMass.Matrix) (sk : ClassicalGame.Secrets) (src : Wire.Source) (pk : Buffer)
    (p : Wire.Payload)

theorem output65Eq (x : PointMass.Mask (Wide.source p.idx)) (v : Seeds) (c : Poly) :
    output (List.ofFn v) (finish65 a sk (ClassicalGame.relation a sk) p x c) =
    encode Wire.packSig 3261 (Reference.Mode65.finalize a sk (ClassicalGame.relation a sk) (Wide.width p.idx)
      (Reference.Mode65.lower p) (draw65 (Reference.Mode65.lower p) x) v c) := by
  let q := trial65 a sk (ClassicalGame.relation a sk) p x c
  have h := HintLoop.mode65 (inputs65 a sk (ClassicalGame.relation a sk) p x c) v
  have eq : Reference.Mode65.finish (Wide.width p.idx) (Reference.Mode65.lower p) q.z q.r q.v v =
      Reference.Mode65.finalize a sk (ClassicalGame.relation a sk) (Wide.width p.idx)
        (Reference.Mode65.lower p) (draw65 (Reference.Mode65.lower p) x) v c := by
    unfold q trial65
    rw [coefficients65Eq _ _ _ _ _ (bound65 p x)]
    rfl
  rw [← eq]
  dsimp only at h
  split at h <;> rename_i e
  · rw [show finish65 a sk (ClassicalGame.relation a sk) p x c = _ from h,e]
    rfl
  · rw [e,encode]
    exact outputSuccess h.1 h.2

def attempt65 (t : ClassicalGame.Full) (tape : Stream.RandomMask) : Option (Bool × Buffer) :=
  (Reference.Mode65.offsets p.idx tape).bind fun x =>
    let y := draw65 (Reference.Mode65.lower p) x
    let v := seed65 src (Wire.rawDigest src pk p) a y
    (BallArray.sample 49 207 (Wire.rawBall src v)).map fun c =>
      output (List.ofFn v) (finish65 a sk t p x c)

theorem attempt65Eq (tape : Stream.RandomMask) :
    attempt65 a sk src pk p (ClassicalGame.relation a sk) tape =
    (Reference.Mode65.trial a sk src pk p tape).map (encode Wire.packSig 3261) := by
  unfold attempt65 Reference.Mode65.trial
  cases Reference.Mode65.offsets p.idx tape with
  | none => rfl
  | some x =>
    simp only [Option.bind_some,Reference.Mode65.step,Reference.Mode65.oracleEq,Reference.Mode65.maskBaseEq,
      seed65Eq _ _ _ _ (bound65 p x),Option.map_map,Function.comp_def,
      output65Eq]
    rfl

#print axioms attempt65Eq
end Attempt65

end LatticePost.Reference.CSource.Polynomial
