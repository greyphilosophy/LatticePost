import DrawVolume
import YieldNumbers

/-! Uniform private draws, arbitrary fixed mode 44 key and hash source.
    A short challenge or mask contributes no release. -/
namespace LatticePost.Reference.Support.Ceiling44
open Sign44 Classical
open PointMass (tuples total)
open Stream (Byte)
open Seeded (Bytes)
noncomputable section
set_option exponentiation.threshold 48000
set_option maxHeartbeats 1400000

variable (a : Matrix) (sk : Secrets) (src : Wire.Source) (m : Msg)

def seed (x : Mask (source m.idx)) :=
  challengeHash src (m.mu,Sign44.encode (image a (draw m.lo x)))

def step (x : Mask (source m.idx)) :=
  let v := seed a src m x
  report (ball src) v (check (w := Sign44.width m.idx) a sk (Sign44.extend (ball src)) m.lo x v)

theorem distinct (v : Sign44.Seeds) (ok : (ball src v).isSome = true) :
    (((Sign44.extend (ball src)) v).val.map Prod.fst).Nodup := by
  cases e : ball src v with
  | none => simp [e] at ok
  | some c =>
    rw [Sign44.extend,e]
    unfold ball at e
    exact (Ball.challenge44 _ _ c e).1

theorem upper :
    total (tuples 1024 (source m.idx)).xs (fun x => yes (step a sk src m x)) ≤
      choices 39 * (Sign44.width m.idx)^1024 := by
  let c := fun x => Sign44.extend (ball src) (seed a src m x)
  refine volume (k := 39) (w := Sign44.width m.idx)
    (Nat.lt_of_lt_of_le (by decide : 0 < 511) (Completion.widths.1 m.idx)) m.lo _
    (fun x => (c x).val) (fun x => respond (maskAt m.lo x) sk (c x)) (fun _ => binary _) ?_ ?_
  · intro x hit
    simp only [step,report] at hit
    split at hit
    · rename_i ok
      refine ⟨(c x).property,distinct _ _ ok,?_⟩
      rw [check] at hit
      split at hit
      · assumption
      · exact False.elim (hit rfl)
    · exact False.elim (hit rfl)
  · intro x y perm eq
    have same : delta sk (c x) = delta sk (c y) := by
      unfold delta
      exact congrArg pack (funext fun i => sameAction (sk.s1 i) _ _ perm)
    funext i
    have h := congrFun eq i
    simp only [respond,maskAt,same] at h
    exact Fin.ext (by omega)

theorem byteCap (rho : Rho) (i : Wire.ProfileId) (msg : Bytes (Codec44.capacity i)) :
    let xs := (tuples 4276 256).xs
    let rule := Signer.Sequence.rule (Checked.draw a sk rho src i msg) Packed.serialize
    total xs (fun x => yes (rule x)) * (source i)^1024 ≤
      xs.length * (choices 39 * (Sign44.width i)^1024) := by
  let req := byteRequest src (pkBytes rho (compress (relation a sk))) i msg
  refine byteBound (n := 1069) (k := 1024) (maskWord i) (zerosBundle i)
    (Checked.draw a sk rho src i msg) (step a sk src req) Packed.serialize ?_ (upper a sk src req)
  intro x
  rw [Checked.draw,Checked.trialEq,Packed.trialEq,Machine.trialEq]
  simp only [run,sampleWords,byteRequest,trade,ClassicalGame.replaceAt,↓reduceDIte]
  split <;> simp only [Option.bind,step,seed,req,byteRequest]

#print axioms upper
#print axioms byteCap
end
end LatticePost.Reference.Support.Ceiling44
