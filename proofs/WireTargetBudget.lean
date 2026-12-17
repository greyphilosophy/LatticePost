import WireTarget

/-! Conditional security budgets for the actual wire-game scores.
    The computational bounds and the digest bound remain hypotheses. -/
namespace LatticePost.QuantumTarget
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n k : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open Stream Seeded

def eps (R : Type) [Field R] (k : Nat) := (Nat.cast (2^k : Nat) : R)⁻¹

private theorem scale {k j m : Nat} (eq : 2^k * m = 2^j) :
    (Nat.cast m : R) * eps R j = eps R k := by
  have h := cancelInv (R := R) (2^j) (Nat.pow_pos (by decide))
  have mult : (Nat.cast (2^k : Nat) : R) * Nat.cast m = Nat.cast (2^j : Nat) := by
    rw [← Semiring.natCast_mul,eq]
  have c := cancelInv (R := R) (2^k) (Nat.pow_pos (by decide))
  unfold eps
  have aux (a b c d : R) (u : a*(b*c) = 1) (v : d*b = 1) : c*a = d := by
    rw [show c*a = (d*b)*(c*a) by rw [v,Semiring.one_mul],
        show d*b*(c*a) = d*(a*(b*c)) by grind,u,Semiring.mul_one]
  exact aux _ _ _ _ (by rw [mult]; exact h) c

private theorem small {w p d c : R} (cmp : w ≤ p + d + c + eps R 133)
    (target : p ≤ eps R 129) (decision : d ≤ eps R 130) (collision : c ≤ eps R 131) :
    w ≤ eps R 128 := by
  have a : 16 * eps R 133 = eps R 129 := by
    rw [Semiring.ofNat_eq_natCast 16]; exact scale (by decide +kernel)
  have b : 8 * eps R 133 = eps R 130 := by
    rw [Semiring.ofNat_eq_natCast 8]; exact scale (by decide +kernel)
  have e : 4 * eps R 133 = eps R 131 := by
    rw [Semiring.ofNat_eq_natCast 4]; exact scale (by decide +kernel)
  have f : 32 * eps R 133 = eps R 128 := by
    rw [Semiring.ofNat_eq_natCast 32]; exact scale (by decide +kernel)
  have pos : 0 ≤ eps R 133 := nonnegInv _
  grind

private theorem large {w p d c : R} (cmp : w ≤ p + d + c + eps R 5)
    (win : 1 ≤ 2*w) (collision : 32*c ≤ 1) : 7 ≤ 32*p ∨ 7 ≤ 32*d := by
  have h : 32 * eps R 5 = 1 := by
    rw [Semiring.ofNat_eq_natCast 32,eps,CommSemiring.mul_comm]
    exact cancelInv 32 (by decide)
  grind

variable {m r t : Nat} (coins : Space X m) (aux : X → Aux) (g : Wire.Strategy b R r t)

theorem smallProbability (pos : 0 < coins.xs.length) (hr : r ≤ 2^59) (ht : t ≤ 2^104)
    (target : targetScore coins aux g ≤ eps R 129)
    (decision : decisionGap coins aux g ≤ eps R 130)
    (collision : digestPairs coins aux (Wire.compileWire g) ≤ eps R 131) :
    wireSuccess coins aux g ≤ eps R 128 :=
  small (comparison coins aux g pos hr ht) target decision collision

theorem halfSuccess (pos : 0 < coins.xs.length) (hr : r ≤ 2^123) (ht : t ≤ 2^104)
    (win : 1 ≤ 2 * wireSuccess coins aux g)
    (collision : 32 * digestPairs coins aux (Wire.compileWire g) ≤ 1) :
    7 ≤ 32 * targetScore coins aux g ∨ 7 ≤ 32 * decisionGap coins aux g := by
  have charge : (Nat.cast (2^918 : Nat) : R)⁻¹ + setupLoss R (2*r) ≤ eps R 5 :=
    costLimit (bits := 913) (cap := 2^124) (by omega) (by decide +kernel) (by decide +kernel)
  exact large (Preorder.le_trans (raw coins aux g pos (by omega) ht)
    (OrderedAdd.add_le_add (Preorder.le_refl _) charge)) win collision

/-- Arithmetic for an external ideal-digest argument. Charge two calls
    per outside read, one per attempt and one at submission. -/
theorem digestArithmetic :
    4096*(2*2^59 + 2^104 + 2)^3 * 2^185 < 2^512 ∧
    4096*(2*2^123 + 2^104 + 2)^3 * 2^125 < 2^512 := by decide +kernel

#print axioms smallProbability
#print axioms halfSuccess
#print axioms digestArithmetic
end
end LatticePost.QuantumTarget
