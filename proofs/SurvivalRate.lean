import Survival
import SetupPair
import ByteJobs

/-! If the entire fixed challenge table fills, the only modeled fatal
    trial event is a short private mask. Transfer the count to bytes. -/
namespace LatticePost.Reference.Signer.Sequence
open PointMass (tuples Tuple total Space)
open Stream (Byte)
open Seeded (Bytes)
variable {α : Type} {n w k r cap den : Nat}

def rule (draw : Tuple n (2^32) → Event α) (pack : α → List Byte)
    (buf : Bytes (4*n)) := (draw (InputWords.read buf)).map (Option.map pack)

theorem transfer (draw : Tuple n (2^32) → Event α) (pack : α → List Byte)
    (c : Seeded.Codec (2^32) w)
    (hit : ∀ x, draw x = none ↔ ¬Stream.enough c k x)
    (pos : 0 < r) (rate : Stream.base (Stream.miss c) r ≤ cap)
    (cert : cap^n * den ≤ (2^32)^n * r^(n+1-k)) :
    fatal (tuples (4*n) 256).xs (rule draw pack) * den ≤ (tuples (4*n) 256).xs.length := by
  have e (x : Tuple n (2^32)) :
      award failed ((draw x).map (Option.map pack)) = Stream.fails c k x := by
    have h := hit x
    unfold Stream.enough at h
    unfold Stream.fails
    cases hx : draw x with
    | none =>
      rw [if_pos (Nat.lt_of_not_le (h.mp hx))]
      rfl
    | some y =>
      have ok := Classical.byContradiction (fun z => Option.noConfusion (hx.symm.trans (h.mpr z)))
      rw [if_neg (Nat.not_lt.mpr ok)]
      cases y <;> rfl
  simp only [fatal,rule,e]
  rw [Setup.wordBytes (Stream.fails c k),Space.size]
  have eq : (256:Nat)^(4*n) = (2^32)^n := by rw [Nat.pow_mul]
  rw [eq]
  simpa only [Nat.one_mul] using Setup.multiple (p := 1) (den := den) c k pos rate
    (n := n) (by rw [Nat.one_mul]; exact cert)

theorem short44 (a : Sign44.Matrix) (sk : Sign44.Secrets) (rho : Sign44.Rho)
    (src : Wire.Source) (filled : ∀ v, (Sign44.ball src v).isSome = true)
    (i : Wire.ProfileId) (msg : Bytes (Codec44.capacity i)) (x : Sign44.RandomMask) :
    Sign44.Checked.draw a sk rho src i msg x = none ↔
      ¬ Stream.enough (Sign44.maskWord i) 1024 x := by
  rw [Sign44.Checked.draw,Sign44.Checked.trialEq,Sign44.Packed.trialEq,Sign44.Machine.trialEq]
  simp only [Sign44.run,Sign44.byteRequest,Sign44.sampleWords]
  split <;> simp_all only [Option.bind,Sign44.report,if_true,not_true_eq_false,
    not_false_eq_true,reduceCtorEq]

theorem short65 (a : PointMass.Matrix) (x : Bounds.Witness) (rho : Seeded.Seed)
    (src : Wire.Source) (filled : ∀ v, Wire.rawBad src v = false)
    (p : Wire.Payload) (words : Stream.RandomMask) :
    Mode65.draw a x rho src p words = none ↔
      ¬ Stream.enough (Stream.maskWord p.idx) 1280 words := by
  rw [Mode65.draw,Mode65.trialEq]
  split <;> simp_all only [Mode65.model,Bool.false_eq_true,if_false,
    not_true_eq_false,not_false_eq_true,reduceCtorEq]

set_option exponentiation.threshold 50000

theorem rate44 (a : Sign44.Matrix) (sk : Sign44.Secrets) (rho : Sign44.Rho)
    (src : Wire.Source) (filled : ∀ v, (Sign44.ball src v).isSome = true)
    (i : Wire.ProfileId) (msg : Bytes (Codec44.capacity i)) :
    fatal (tuples 4276 256).xs (rule (Sign44.Checked.draw a sk rho src i msg)
      Sign44.Packed.serialize) * 2^416 ≤ (tuples 4276 256).xs.length :=
  transfer (n := 1069) (k := 1024) (den := 2^416) (Sign44.Checked.draw a sk rho src i msg)
    Sign44.Packed.serialize (Sign44.maskWord i) (short44 _ _ _ _ filled _ _) (by decide) (Sign44.maskCap i)
    (by decide +kernel)

theorem rate65 (a : PointMass.Matrix) (x : Bounds.Witness) (rho : Seeded.Seed)
    (src : Wire.Source) (filled : ∀ v, Wire.rawBad src v = false) (p : Wire.Payload) :
    fatal (tuples 5300 256).xs (rule (Mode65.draw a x rho src p)
      Mode65.serialize) * 2^309 ≤ (tuples 5300 256).xs.length :=
  transfer (n := 1325) (k := 1280) (den := 2^309) (Mode65.draw a x rho src p)
    Mode65.serialize (Stream.maskWord p.idx) (short65 _ _ _ _ filled _) (by decide) (Stream.maskCap p.idx)
    (by decide +kernel)

#print axioms rate44
#print axioms rate65

#print axioms transfer
#print axioms short44
#print axioms short65
end LatticePost.Reference.Signer.Sequence
