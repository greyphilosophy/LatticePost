import CommitmentBinding

/-! Match the systematic Module-SIS convention and the numerical radii
    in the round-three Dilithium analysis, equations (7) and (8).
    This is a statement about the relations, not a hardness estimate. -/
namespace LatticePost.Strong
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast

def systematic (a : Matrix) (bound : Int) (z : Response) (u : Full) : Prop :=
  (z ≠ (fun _ => 0) ∨ u ≠ (fun _ _ => 0)) ∧
  (∀ i, -bound ≤ z i ∧ z i ≤ bound) ∧
  (∀ row, Forgery.Bounded (u row) bound) ∧
  ∀ row i, (u row i + mat a z row i) % 8380417 = 0

def completion (a : Matrix) (z : Response) : Full :=
  fun row i => -center (mat a z row i)

def selfRadius : Int := max (524288-196) (2*261888 + 1 + 2^12 * 49)
def strongRadius : Int := max (2*(524288-196)) (4*261888 + 2)

theorem radii : selfRadius = 724481 ∧ strongRadius = 1048184 ∧
    (1047554 : Int) = strongRadius - 630 := by decide +kernel

theorem contained (a : Matrix) (z : Response) (ok : short a z)
    {bound : Int} (room : 1047554 ≤ bound) : systematic a bound z (completion a z) := by
  refine ⟨.inl ok.1,?_,?_,?_⟩
  · intro i; have := ok.2.1 i; omega
  · intro row i; have := ok.2.2 row i; unfold completion; omega
  · intro row i; unfold completion center; omega

theorem standard (a : Matrix) (z : Response) (ok : short a z) :
    systematic a strongRadius z (completion a z) :=
  contained a z ok (by rw [radii.2.1]; decide +kernel)

#print axioms radii
#print axioms contained
#print axioms standard
end
end LatticePost.Strong
