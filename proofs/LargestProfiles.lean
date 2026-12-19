import Ceiling44
import Ceiling65
import CapVolume
import IdealFork

/-! Functional availability at tag 255. The bounds concern the chance
    that the modeled honest signer returns a packet on uniform private
    input bytes. Neither the key nor the hash source is averaged. -/
namespace LatticePost.Reference.Support
open Signer
open PointMass (tuples Space)
open Seeded (Bytes)
open Stream (Byte)
noncomputable section
set_option exponentiation.threshold 100000
set_option maxHeartbeats 1600000

def largest : Wire.ProfileId := 32

theorem sizes : Wire.code largest = 255 ∧ Codec44.capacity largest = 1152 ∧
    Wire.capacity largest = 1440 := by decide +kernel

def maxLimit := 2^64-1

def volume44 := choices 39 * (Sign44.width largest)^1024
def offsets44 := (Sign44.source largest)^1024

theorem arithmetic44 : 131072 * volume44 * 2^183 < offsets44 ∧
    maxLimit * volume44 * 2^136 < offsets44 := by
  rw [volume44,choices,← Fork.Ideal.fastEq]
  decide +kernel

theorem largest44 (a : Sign44.Matrix) (sk : Sign44.Secrets) (rho : Sign44.Rho)
    (src : Wire.Source) (msg : Bytes (Codec44.capacity largest))
    (pad : Bytes 4276) (k : Nat) :
    let xs := (tuples 4276 256).xs
    let rule := Sequence.rule (Sign44.Checked.draw a sk rho src largest msg) Sign44.Packed.serialize
    (k ≤ 131072 → score xs pad released rule k * 2^183 < xs.length^k) ∧
    (k ≤ maxLimit → score xs pad released rule k * 2^136 < xs.length^k) := by
  let xs := (tuples 4276 256).xs
  have pos : 0 < xs.length := by
    rw [show xs = (tuples 4276 256).xs from rfl,Space.size]
    exact Nat.pow_pos (by decide)
  let f := Sequence.rule (Sign44.Checked.draw a sk rho src largest msg) Sign44.Packed.serialize
  have h := rare xs pos pad f offsets44 volume44
    (Ceiling44.byteCap a sk src rho largest msg) k
  exact ⟨fun le => h _ _ le arithmetic44.1,fun le => h _ _ le arithmetic44.2⟩

#print axioms arithmetic44
#print axioms largest44

def volume65 := choices 49 * (Wide.width largest)^1280
def offsets65 := (Wide.source largest)^1280

theorem arithmetic65 : 131072 * volume65 * 2^81 < offsets65 ∧
    maxLimit * volume65 * 2^34 < offsets65 := by
  rw [volume65,choices,← Fork.Ideal.fastEq]
  decide +kernel

theorem largest65 (a : PointMass.Matrix) (x : Bounds.Witness) (rho : Seeded.Seed)
    (src : Wire.Source) (msg : Bytes (Wire.capacity largest))
    (pad : Bytes 5300) (k : Nat) :
    let xs := (tuples 5300 256).xs
    let rule := Sequence.rule (Mode65.draw a x rho src ⟨largest,msg⟩) Mode65.serialize
    (k ≤ 131072 → score xs pad released rule k * 2^81 < xs.length^k) ∧
    (k ≤ maxLimit → score xs pad released rule k * 2^34 < xs.length^k) := by
  let xs := (tuples 5300 256).xs
  have pos : 0 < xs.length := by
    rw [show xs = (tuples 5300 256).xs from rfl,Space.size]
    exact Nat.pow_pos (by decide)
  let f := Sequence.rule (Mode65.draw a x rho src ⟨largest,msg⟩) Mode65.serialize
  have h := rare xs pos pad f offsets65 volume65
    (Ceiling65.byteCap a src x rho ⟨largest,msg⟩) k
  exact ⟨fun le => h _ _ le arithmetic65.1,fun le => h _ _ le arithmetic65.2⟩

#print axioms arithmetic65
#print axioms largest65
end
end LatticePost.Reference.Support
