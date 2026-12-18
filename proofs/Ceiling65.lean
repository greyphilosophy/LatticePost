import DrawVolume
import YieldNumbers

/-! Upper bound for a mode 65 honest trial using the mask-dependent
    hash input. No independence between the offset and seed is assumed. -/
namespace LatticePost.Reference.Support.Ceiling65
open PointMass Transform ClassicalGame Classical QuantumForgery
open Stream (Byte)
noncomputable section
set_option exponentiation.threshold 48000
set_option maxHeartbeats 1600000

variable (a : Matrix) (sk : Secrets) (src : Wire.Source) (m : Wide.Msg)

def seed (x : Mask (Wide.source m.idx)) :=
  Wire.rawH src (m.mu,ClassicalGame.encode (image a (draw m.lo x)))

def step (x : Mask (Wide.source m.idx)) : Signer.Event Signature :=
  let v := seed a src m x
  if Wire.rawBad src v then none else
    some (check (w := Wide.width m.idx) a sk (Wire.rawExpand src) m.lo x v)

theorem upper :
    total (tuples 1280 (Wide.source m.idx)).xs (fun x => yes (step a sk src m x)) ≤
      choices 49 * (Wide.width m.idx)^1280 := by
  let c := fun x => Wire.rawExpand src (seed a src m x)
  refine volume (k := 49) (w := Wide.width m.idx)
    (Wide.sizes m.idx).1 m.lo _ (fun x => (c x).val)
    (fun x => respond (maskAt m.lo x) sk (c x)) (fun _ => binary _) ?_ ?_
  · intro x hit
    simp only [step] at hit
    split at hit
    · exact False.elim (hit rfl)
    · rename_i ok
      refine ⟨(c x).property,Mode65.distinct _ _ (Bool.eq_false_iff.mpr ok),?_⟩
      rw [check] at hit
      split at hit
      · assumption
      · exact False.elim (hit rfl)
  · intro x y perm eq
    have same : delta sk (c x) = delta sk (c y) := by
      unfold delta
      exact congrArg pack (funext fun i => sameAction (sk.s1 i) _ _ perm)
    funext i
    have h := congrFun eq i
    simp only [respond,maskAt,same] at h
    exact Fin.ext (by omega)

theorem byteCap (x : Bounds.Witness) (rho : Seeded.Seed) (p : Wire.Payload) :
    let xs := (tuples 5300 256).xs
    let rule := Signer.Sequence.rule (Mode65.draw a x rho src p) Mode65.serialize
    total xs (fun y => yes (rule y)) * (Wide.source p.idx)^1280 ≤
      xs.length * (choices 49 * (Wide.width p.idx)^1280) := by
  let req := Wire.attemptInput src (Wire.publicBytes rho (publicKey x a)) p
  refine byteBound (n := 1325) (k := 1280) (Stream.maskWord p.idx) (Mode65.pad p.idx)
    (Mode65.draw a x rho src p) (step a (Recovery.secrets x) src req) Mode65.serialize
    ?_ (upper a _ src req)
  intro y
  rw [Mode65.draw,Mode65.trialEq]
  simp only [step,seed,req,Mode65.model,Wide.honest,Wide.point,Wire.attemptInput,
    Mode65.bundle,Stream.trade,replaceAt,↓reduceDIte]

#print axioms upper
#print axioms byteCap
end
end LatticePost.Reference.Support.Ceiling65
