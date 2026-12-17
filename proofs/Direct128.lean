import DirectPlayers

/-! The same conditional work statement under the original two
    full-input assumptions. Either route suffices independently. -/
namespace LatticePost.DirectWork
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open QuantumTarget FullColumn

variable (coins : Space X m) (aux : X → Aux) (g : Wire.Strategy b R r t)
variable {w : Nat}

/-- Here the digest pairs come from the uniform experiment. -/
def UniformDigest :=
  (Nat.cast (2^918 : Nat) : R) * digestPairs coins aux (Wire.compileWire g) ≤
    Nat.cast (digestUnits r t)

theorem witness128 (pos : 0 < coins.xs.length) (budget : original w r t ≤ 2^128)
    (digestOK : UniformDigest coins aux g) :
    cost .decision w r t ≤ ceiling ∧ cost .target w r t ≤ ceiling ∧
    wireSuccess coins aux g ≤ succeed coins aux (target aux g) +
      distinguish coins (decision aux g) + eps R 39 := by
  obtain ⟨hr,ht,_,_⟩ := room w budget
  obtain ⟨dc,tc,_,_⟩ := bothCosts w budget
  refine ⟨dc,tc,?_⟩
  have charge : units r t * 2^39 ≤ 2^918 :=
    Nat.le_trans (Nat.mul_le_mul_right _ (monotoneUnits hr ht)) arithmetic.1
  have h := QuantumTarget.raw coins aux g pos (by omega) (by omega)
  rw [Semiring.add_assoc] at h
  rw [(scores coins aux g).1,(scores coins aux g).2]
  exact Preorder.le_trans h (OrderedAdd.add_le_add (Preorder.le_refl _)
    (FullColumn.loss digestOK charge))

/- The realization predicates must enforce the actual computational
   model, including allowed memory and independent oracles. -/
variable (paidD : Player b R X Check → Nat → Prop)
variable (paidP : Player b R X (Option Offer) → Nat → Prop)

def DecisionSecure (limit : Nat) :=
  ∀ p u, u ≤ limit → paidD p u → 32 * distinguish coins p ≤ 7

def TargetSecure (limit : Nat) :=
  ∀ p u, u ≤ limit → paidP p u → 32 * succeed coins aux p ≤ 7

theorem work128 (pos : 0 < coins.xs.length) (budget : original w r t ≤ 2^128)
    (digestOK : UniformDigest coins aux g)
    (runD : paidD (decision aux g) (cost .decision w r t))
    (runP : paidP (target aux g) (cost .target w r t))
    (hardD : DecisionSecure coins paidD ceiling)
    (hardP : TargetSecure coins aux paidP ceiling) :
    2 * wireSuccess coins aux g < 1 := by
  obtain ⟨dc,tc,cmp⟩ := witness128 coins aux g pos budget digestOK
  have boundD := hardD _ _ dc runD
  have boundP := hardP _ _ tc runP
  exact belowHalf (by decide +kernel) cmp (by grind)

#print axioms witness128
#print axioms work128
end
end LatticePost.DirectWork
