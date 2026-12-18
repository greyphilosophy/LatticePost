import SurvivalRate
import Initialized

/-! Concrete requests can change tag, payload and retry cap. Keep the
    imported key and hash source fixed for the entire list. -/
namespace LatticePost.Reference.Signer.Sequence
open Seeded (Bytes)
open Stream (Byte)
open PointMass (tuples)
noncomputable section
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 50000

structure Task44 where
  idx : Wire.ProfileId
  msg : Bytes (Codec44.capacity idx)
  cap : Nat

structure Task65 where
  payload : Wire.Payload
  cap : Nat

def request44 (a : Sign44.Matrix) (sk : Sign44.Secrets) (rho : Sign44.Rho)
    (src : Wire.Source) (q : Task44) : Request (Bytes 4276) (List Byte) :=
  ⟨q.cap,rule (n := 1069) (Sign44.Checked.draw a sk rho src q.idx q.msg) Sign44.Packed.serialize⟩

def request65 (a : PointMass.Matrix) (x : Bounds.Witness) (rho : Seeded.Seed)
    (src : Wire.Source) (q : Task65) : Request (Bytes 5300) (List Byte) :=
  ⟨q.cap,rule (n := 1325) (Mode65.draw a x rho src q.payload) Mode65.serialize⟩

theorem matchesJob {n : Nat} {α : Type} (t : Nat → Bytes (4*n))
    (draw : PointMass.Tuple n (2^32) → Event α) (pack : α → List Byte) (cap : Nat) :
    job t ⟨cap,rule draw pack⟩ = byteJob draw pack t true true cap := rfl

theorem loss44 (a : Sign44.Matrix) (sk : Sign44.Secrets) (rho : Sign44.Rho)
    (src : Wire.Source) (filled : ∀ v, (Sign44.ball src v).isSome = true)
    (tasks : List Task44) (pad : Bytes 4276) :
    let qs := tasks.map (request44 a sk rho src)
    let xs := (tuples 4276 256).xs
    nominal xs pad qs * 2^416 ≤ count xs pad qs * 2^416 +
      exposure qs * xs.length^(limit qs) := by
  refine loss _ _ _ _ ?_
  intro q h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  dsimp only [request44]
  exact rate44 a sk rho src filled p.idx p.msg

theorem loss65 (a : PointMass.Matrix) (x : Bounds.Witness) (rho : Seeded.Seed)
    (src : Wire.Source) (filled : ∀ v, Wire.rawBad src v = false)
    (tasks : List Task65) (pad : Bytes 5300) :
    let qs := tasks.map (request65 a x rho src)
    let xs := (tuples 5300 256).xs
    nominal xs pad qs * 2^309 ≤ count xs pad qs * 2^309 +
      exposure qs * xs.length^(limit qs) := by
  refine loss _ _ _ _ ?_
  intro q h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  dsimp only [request65]
  exact rate65 a x rho src filled p.payload

#print axioms matchesJob
#print axioms loss44
#print axioms loss65
end
end LatticePost.Reference.Signer.Sequence
