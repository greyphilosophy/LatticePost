import HeldPlan

/-! The loss compared with processing later jobs even after a fatal
    mask shortage. Both sides count full private byte tapes. -/
namespace LatticePost.Reference.Signer.Sequence
open Seeded (Bytes)
open PointMass (tuples)
set_option exponentiation.threshold 50000

theorem held44 (a : Sign44.Matrix) (sk : Sign44.Secrets) (rho : Sign44.Rho)
    (src : Wire.Source) (filled : ∀ v, (Sign44.ball src v).isSome = true)
    (tasks : List Task44) (pad : Bytes 4276) (budget : held (tasks.map Task44.cap)) :
    let qs := tasks.map (request44 a sk rho src)
    let xs := (tuples 4276 256).xs
    nominal xs pad qs * 2^388 ≤ count xs pad qs * 2^388 + xs.length^(limit qs) := by
  have h : held ((tasks.map (request44 a sk rho src)).map Request.cap) := by
    rw [List.map_map]
    exact budget
  exact heldLoss _ pad _ 388 h (loss44 a sk rho src filled tasks pad)

#print axioms held44

theorem held65 (a : PointMass.Matrix) (x : Bounds.Witness) (rho : Seeded.Seed)
    (src : Wire.Source) (filled : ∀ v, Wire.rawBad src v = false)
    (tasks : List Task65) (pad : Bytes 5300) (budget : held (tasks.map Task65.cap)) :
    let qs := tasks.map (request65 a x rho src)
    let xs := (tuples 5300 256).xs
    nominal xs pad qs * 2^281 ≤ count xs pad qs * 2^281 + xs.length^(limit qs) := by
  have h : held ((tasks.map (request65 a x rho src)).map Request.cap) := by
    rw [List.map_map]
    exact budget
  exact heldLoss _ pad _ 281 h (loss65 a x rho src filled tasks pad)

#print axioms held65
end LatticePost.Reference.Signer.Sequence
