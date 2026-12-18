import Hardness.Claim
/-! A control on the counting argument. The empty program cannot submit a
    packet for any budget, even when all calls would be affordable. -/
namespace LatticePost.Fixed
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded Stream Wire
noncomputable section
set_option exponentiation.threshold 66000
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LinearOrder R] [OrderedRing R]

omit [OrderedRing R] [LinearOrder R] in
theorem zeroKill (h : Prop) : killed h (0 : R) = 0 := by
  unfold killed; split <;> rfl

theorem idleProbability (c : R) (w r t : Nat) :
    probability c [] w r t = 0 := by
  simp only [probability,score,sampleRaw,run,List.getElem?_nil,avgZero,zeroKill]

theorem idleHard : ∀ (F : Type) [Field F] [LinearOrder F] [OrderedRing F] (c : F),
    0 < c → 2*c*c = 1 → ∀ (w r t : Nat), fits [] w r t → 2 * probability c [] w r t < 1 := by
  intro F _ _ _ c _ _ w r t _
  rw [idleProbability,Semiring.mul_zero]
  exact OrderedRing.zero_lt_one

#print axioms idleHard
end
end LatticePost.Fixed
