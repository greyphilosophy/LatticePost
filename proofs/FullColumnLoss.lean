import FullColumnGame

/-! Combine hidden setup, signing simulation and an explicitly external
    digest estimate in integers with common denominator 2^918. -/
namespace LatticePost.FullColumn
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

open QuantumTarget

def digestUnits (reads trials : Nat) := 4096*(2*reads + trials + 2)^3 * 2^406

def units (reads trials : Nat) := digestUnits reads trials + numerator (2*reads)

theorem monotoneUnits {a c : Nat} (hr : r ≤ a) (ht : t ≤ c) : units r t ≤ units a c := by
  unfold units digestUnits numerator
  have sq := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hr) 2)
  exact Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left (by omega) 3)))
    (Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_right _ sq)
      (Nat.mul_le_mul_right _ sq)) _)

theorem arithmetic :
    units (2^106) (2^102) * 2^39 ≤ 2^918 ∧
    units (2^123) (2^104) * 2^5 ≤ 2^918 ∧
    units (2^59) (2^104) * 2^133 ≤ 2^918 := by decide +kernel

variable (coins : Space X m) (aux : X → Aux) (g : Wire.Strategy b R r t)

/-- External ideal digest bound for the structured collision client,
    including the cost of uncomputing a mixed answer. -/
def DigestEstimate :=
  (Nat.cast (2^918 : Nat) : R) * collisions coins aux g ≤ Nat.cast (digestUnits r t)

theorem loss {e : Nat} {c : R}
    (digestOK : (Nat.cast (2^918 : Nat) : R) * c ≤ Nat.cast (digestUnits r t))
    (budget : units r t * 2^e ≤ 2^918) :
    c + (eps R 918 + setupLoss R (2*r)) ≤ eps R e := by
  let D := (Nat.cast (2^918 : Nat) : R)
  have scaledLoss :
      D * (c + (eps R 918 + setupLoss R (2*r))) ≤
        Nat.cast (units r t) := by
    unfold D eps units
    rw [Semiring.left_distrib,Seeded.scaled,Semiring.natCast_add]
    exact OrderedAdd.add_le_add digestOK (Preorder.le_refl _)
  have bound := natLe (R := R) budget
  rw [Semiring.natCast_mul] at bound
  have h := OrderedRing.mul_le_mul_of_nonneg_right scaledLoss (natPos (2^e))
  have step := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_trans h bound)
    (nonnegInv (2^918))
  unfold D at step
  rw [← Semiring.mul_assoc,← Semiring.mul_assoc,cancelInv _ (by decide +kernel),
    Semiring.one_mul] at step
  have w := OrderedRing.mul_le_mul_of_nonneg_right step (nonnegInv (2^e))
  rw [Semiring.mul_assoc,CommSemiring.mul_comm (Nat.cast (2^e : Nat) : R),
    cancelInv _ (Nat.pow_pos (by decide)),Semiring.one_mul,Semiring.mul_one] at w
  exact w

theorem comparison {e a c : Nat} (pos : 0 < coins.xs.length)
    (hr : r ≤ a) (ht : t ≤ c) (fit : 3*a+1 ≤ 2^125) (trials : c ≤ 2^104)
    (digestOK : DigestEstimate coins aux g) (budget : units a c * 2^e ≤ 2^918) :
    wireSuccess coins aux g ≤ score coins aux (compile aux g) + eps R e := by
  have step := FullColumn.raw coins aux g pos (by omega) (Nat.le_trans ht trials)
  rw [Semiring.add_assoc] at step
  exact Preorder.le_trans step (OrderedAdd.add_le_add (Preorder.le_refl _)
    (loss (c := collisions coins aux g) digestOK (Nat.le_trans
      (Nat.mul_le_mul_right _ (monotoneUnits hr ht)) budget)))

#print axioms monotoneUnits
#print axioms arithmetic
#print axioms loss
#print axioms comparison
end
end LatticePost.FullColumn
