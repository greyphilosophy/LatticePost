import WireTargetBudget
import QuantumForgeryChecks
import PublicSupport

/-! Exercise the direct comparison on an adaptive game and check the
    conditions that distinguish this target from the looser seed game. -/
namespace LatticePost.QuantumTarget
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n k : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open Adaptive.Examples

theorem exampleSplit (addr : Fin 2 → Input) (msg out : Fin 2 → Frame)
    (d : DigestFn) (f : Expand) :
    let g := scenario (R := R) addr msg out d f
    uniform (fullScore g) = uniform (score g) + uniform (pairScore g) ∧
      ∀ a col, Limited 5 2 (reader g a col) :=
  ⟨split _,readerBound _⟩

theorem wrongSeed (a : Matrix) (col : Relation) (f : Expand) (o : Offer) (v : Seeds)
    (neq : o.seed ≠ v) : ¬ accepts a col f o v :=
  fun ok => neq ok.1

theorem tooMany (a : Matrix) (col : Relation) (f : Expand) (o : Offer) (v : Seeds)
    (many : 56 ≤ (digits 1536).xs.countP o.marked) : ¬ accepts a col f o v := by
  intro ok
  have := ok.2.1.2.1
  omega

theorem unmarked (a : Matrix) (col : Relation) (f : Expand) (o : Offer) (v : Seeds)
    (r : Row) (i : Index) (off : o.marked (output r i) = false)
    (large : o.vector.u r i < -462592 ∨ o.vector.u r i > 462592) :
    ¬ accepts a col f o v := by
  intro ok
  have := ok.2.1.2.2 r i off
  omega

/-- The exceptional digit at the wrap makes a difference of one. -/
theorem endpoints :
    center (523776 * useHint true 0 - 0) = -523777 ∧
    center (523776 * useHint false 8118529 - 8118529) = 261888 ∧
    center (523776 * useHint false 261888 - 261888) = -261888 := by decide +kernel

#print axioms exampleSplit
#print axioms wrongSeed
#print axioms tooMany
#print axioms unmarked
#print axioms endpoints
end
end LatticePost.QuantumTarget
