import BaselineReady

/-! Each primitive hypothesis has its own independent input, player,
    success rule and budget. The resource predicates are hypotheses.
    No relation between different players' success rates is assumed. -/
namespace LatticePost.Baseline
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open FullColumn

open QuantumTarget

variable (coins : Space X m) (aux : X → Aux)

def keyOnly (p : PublicPlayer b R) :=
  (good R)⁻¹ * boundedGame coins aux p

variable (g : Wire.Strategy b R r t) {w : Nat}

def decider := pairedClient coins aux (FullColumn.compile aux g)
def relationClient := Strong.matrixClient coins aux g

theorem comparison (pos : 0 < coins.xs.length) (cost : original w r t ≤ 2^128)
    (ideal : DigestEstimate coins aux g) :
    Strong.success coins aux g ≤ keyOnly coins aux (publicClient g) +
      2 * mlwe (decider coins aux g) + msis (relationClient coins aux g) + eps R 39 := by
  rw [keyOnly,conditionalEq,decider,mlweEq,pairedRate,relationClient,msisEq,Strong.scoreEq]
  exact (Strong.rounded coins aux g pos cost ideal).2.2

theorem alternative (pos : 0 < coins.xs.length) (cost : original w r t ≤ 2^128)
    (ideal : DirectWork.UniformDigest coins aux g) :
    Strong.success coins aux g ≤ DirectWork.succeed coins aux (DirectWork.target aux g) +
      mlwe (directClient coins (DirectWork.decision aux g)) +
      msis (relationClient coins aux g) + eps R 39 := by
  rw [mlweEq,directRate,relationClient,msisEq,Strong.scoreEq]
  exact (Strong.direct coins aux g pos cost ideal).2.2.2

theorem noAttempts (pos : 0 < coins.xs.length) (g₀ : Wire.Strategy b R r 0) :
    Strong.success coins aux g₀ ≤ keyOnly coins aux (publicClient g₀) + setupLoss R (2*r) := by
  rw [keyOnly,conditionalEq]
  exact Strong.keyOnly coins aux pos g₀

theorem oneLarge (pos : 0 < coins.xs.length) (cost : original w r t ≤ 2^128)
    (ideal : DigestEstimate coins aux g) (win : 1 ≤ 2 * Strong.success coins aux g) :
    1 ≤ 8 * keyOnly coins aux (publicClient g) + 2 * eps R 39 ∨
    1 ≤ 8 * mlwe (decider coins aux g) + 2 * eps R 39 ∨
    1 ≤ 8 * msis (relationClient coins aux g) + 2 * eps R 39 := by
  have := comparison coins aux g pos cost ideal
  grind

/-- Realization includes public input conversion, all private table and
    oracle costs, initial states, local computation, gates and memory. -/
structure Machine (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] where
  ordinary : PublicPlayer b R → Nat → Prop
  decision : Decision b R → Nat → Prop
  matrix : Strong.MatrixPlayer b R → Nat → Prop

variable (machine : Machine b R)
def realizable (w : Nat) :=
  machine.ordinary (publicClient g) (RoundedBridge.charge w r t) ∧
  machine.decision (decider coins aux g) (RoundedBridge.charge w r t) ∧
  machine.matrix (relationClient coins aux g) (Strong.bill w r t)

def secure (O D S : R) :=
  (∀ p c, c ≤ ceiling → machine.ordinary p c → keyOnly coins aux p ≤ O) ∧
  (∀ p c, c ≤ ceiling → machine.decision p c → mlwe p ≤ D) ∧
  (∀ p c, c ≤ ceiling → machine.matrix p c → msis p ≤ S)

theorem covered (pos : 0 < coins.xs.length) (cost : original w r t ≤ 2^128)
    (ideal : DigestEstimate coins aux g) (paid : realizable coins aux g machine w)
    {O D S : R} (bounds : secure coins aux machine O D S) :
    Strong.success coins aux g ≤ O + 2*D + S + eps R 39 := by
  have h := comparison coins aux g pos cost ideal
  have ho := bounds.1 _ _ (RoundedBridge.fitsBudget cost) paid.1
  have hd := bounds.2.1 _ _ (RoundedBridge.fitsBudget cost) paid.2.1
  have hm := bounds.2.2 _ _ (Strong.cost cost).1 paid.2.2
  grind

#print axioms comparison
#print axioms alternative
#print axioms noAttempts
#print axioms oneLarge
#print axioms covered
end
end LatticePost.Baseline
