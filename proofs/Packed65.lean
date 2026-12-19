import Machine65
import PackedLoops
import SignerLoop

/-! Reconstruct the payload by dividing into radix digits, and use
    the little-endian loops for the high parts and response bytes. -/
namespace LatticePost.Reference.Mode65
open PointMass Transform ClassicalGame Classical
open Wire (Source)
open Stream (Byte RandomMask)
noncomputable section
set_option maxHeartbeats 1900000

def maskBase (p : Wire.Payload) : ClassicalGame.Vector :=
  let digits := (Radix.encode (Wire.radixPos p.idx) p.data 1280).2
  fun j =>
    let u := ((digits j).val : Int) - Wide.halfRadix p.idx
    u * Wide.width p.idx + if u ≥ 0 then 1 else 0

theorem maskBaseEq (p : Wire.Payload) : maskBase p = lower p := by
  rw [maskBase,(Radix.encode65 p).2]
  rfl

def oracle (src : Source) (x : Input) : Seeds :=
  let hi := Bits.pack (bits := 4) 768 x.2
  Stream.first 48 (src (false,List.ofFn x.1 ++ List.ofFn hi))

theorem oracleEq (src : Source) : oracle src = Wire.rawH src := by
  funext x
  rw [oracle,Bits.packEq (by unfold Bits.supported; decide)]
  rfl

def serialize (s : Signature) : List Byte :=
  List.ofFn s.1 ++ (List.ofFn (Bits.pack (bits := 20) 3200 (Wire.fields s.2.1)) ++
    Wire.Sparse.packHint (rows := 6) 55 s.2.2)

theorem serializeEq (s : Signature) : serialize s = Wire.packSig s := by
  rw [serialize,Bits.packEq (by unfold Bits.supported; decide)]
  rfl

/-- Candidate decoding from the response bytes. Authentication is separate. -/
def recover (tag : Byte) (xs : List Byte) : Option (Wire.Payload × Signature) := do
  let i ← Wire.profile tag
  let s ← Wire.parseSig xs
  let msg ← Radix.run (Wire.capacity i) i (Wide.width i)
    (Bits.response65 (Wire.front 3200 (xs.drop 48)))
  return (⟨i,msg⟩,s)

theorem recoverEq (tag : Byte) (xs : List Byte) :
    recover tag xs = Wire.submission tag xs := by
  have parse (s : Signature) (h : Wire.parseSig xs = some s) :
      s.2.1 = Wire.unpackZ (Wire.front 3200 (xs.drop 48)) := by
    obtain ⟨ok,rfl⟩ := (Wire.parseSigIff _ _).mp h
    have e := Wire.sigRound s ok
    exact (congrArg (fun v : Signature => v.2.1) e).symm
  simp only [recover,Wire.submission,Option.bind_eq_bind]
  cases Wire.profile tag with
  | none => simp only [Option.bind]
  | some i =>
    cases hs : Wire.parseSig xs with
    | none => simp only [Option.bind]
    | some s =>
      simp only [Option.bind,parse s hs,← Bits.decode65Eq]
      cases Radix.run (Wire.capacity i) i (Wide.width i)
        (Bits.response65 (Wire.front 3200 (xs.drop 48))) <;> rfl

def step (a : Matrix) (sk : Secrets) (src : Source) (pk : List Byte)
    (p : Wire.Payload) (x : Mask (Wide.source p.idx)) : Signer.Event Signature :=
  let lo := maskBase p
  let w := Wide.width p.idx
  let y := maskAt (w := w) lo x
  let v := oracle src (Wire.rawDigest src pk p,encode (flatten (product a y)))
  (BallArray.sample 49 207 (Wire.rawBall src v)).map fun c =>
    finalize a sk (relation a sk) w lo y v c

def trial (a : Matrix) (sk : Secrets) (src : Source) (pk : List Byte)
    (p : Wire.Payload) (words : RandomMask) : Signer.Event Signature :=
  (offsets p.idx words).bind (step a sk src pk p)

def model (a : Matrix) (sk : Secrets) (src : Source) (pk : List Byte)
    (p : Wire.Payload) (d : Wide.Bundle) : Signer.Event Signature :=
  let m := Wire.attemptInput src pk p
  let v := Wire.rawH src (Wide.point a m d)
  if Wire.rawBad src v then none else some ((Wide.honest a sk (Wire.rawExpand src)).check m d v)

theorem resultAt (a : Matrix) (sk : Secrets) (src : Source) (pk : List Byte)
    (p : Wire.Payload) (d : Wide.Bundle) :
    step a sk src pk p (d p.idx) = model a sk src pk p d := by
  let v := Wire.rawH src (Wide.point a (Wire.attemptInput src pk p) d)
  let w := Wide.width p.idx
  let y := maskAt (w := w) (lower p) (d p.idx)
  have point :
      (Wire.rawDigest src pk p,encode (flatten (mat a y))) =
        Wide.point a (Wire.attemptInput src pk p) d := rfl
  dsimp only [y,w] at point
  simp only [step,maskBaseEq,oracleEq,productEq,point,challengeEq,model]
  by_cases h : Wire.rawBad src v = true
  · exact (by
      unfold v at h
      simp only [h,if_true,Option.map_none])
  · have good : Wire.rawBad src v = false := Bool.eq_false_iff.mpr h
    have finish := finalizeEq a sk (Wire.rawExpand src) p (d p.idx) v (distinct src v good)
    unfold v at h
    simp only [h]
    exact congrArg some finish

theorem trialEq (a : Matrix) (sk : Secrets) (src : Source) (pk : List Byte)
    (p : Wire.Payload) (words : RandomMask) :
    trial a sk src pk p words =
    if Stream.enough (Stream.maskWord p.idx) 1280 words then
      model a sk src pk p (bundle p.idx words) else none := by
  rw [trial,offsetsEq]
  split
  · simp only [Option.bind]
    exact resultAt a sk src pk p (bundle p.idx words)
  · simp only [Option.bind]

#print axioms maskBaseEq
#print axioms oracleEq
#print axioms serializeEq
#print axioms recoverEq
#print axioms trialEq
end
end LatticePost.Reference.Mode65
