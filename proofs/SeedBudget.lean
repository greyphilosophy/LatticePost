import SeedComparison

/-! Connect the query caps directly to the two simulation terms.
    A small loss leaves three success or advantage terms to estimate. -/
namespace LatticePost.Seeded
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

/-- Numerator with denominator 2^918, including signing replacement. -/
def numerator (k : Nat) := 1 + (4 * k^2 * 2^406 + 4 * k^2 * 2^662)

private theorem scale {m a n : Nat} (h : m*a = n) (pos : 0 < m) :
    (Nat.cast n : R) * (Nat.cast m : R)⁻¹ = Nat.cast a := by
  rw [← h,Semiring.natCast_mul]
  have aux (x y z : R) (eq : z*x = 1) : x*y*z = y := by
    rw [show x*y*z = z*x*y by grind,eq,Semiring.one_mul]
  exact aux _ _ _ (cancelInv m pos)

theorem scaled (k : Nat) :
    (Nat.cast (2^918 : Nat) : R) * ((Nat.cast (2^918 : Nat) : R)⁻¹ + setupLoss R k) =
      Nat.cast (numerator k) := by
  have a := scale (R := R) (m := 2^256) (a := 2^662) (n := 2^918)
    (by decide +kernel) (by decide +kernel)
  have b := scale (R := R) (m := 2^512) (a := 2^406) (n := 2^918)
    (by decide +kernel) (by decide +kernel)
  have c := cancelInv (R := R) (2^918) (by decide +kernel)
  unfold setupLoss loss numerator
  simp only [Semiring.natCast_add,Semiring.natCast_one,Semiring.natCast_mul,
    Semiring.natCast_pow k 2,← Semiring.ofNat_eq_natCast 4]
  rw [Semiring.left_distrib,Semiring.left_distrib,
    ← Semiring.mul_assoc _ _ (4*(Nat.cast k : R)^2),
    ← Semiring.mul_assoc _ _ (4*(Nat.cast k : R)^2),a,b]
  rw [CommSemiring.mul_comm (Nat.cast (2^918 : Nat) : R),c,
      CommSemiring.mul_comm (Nat.cast (2^406 : Nat) : R),
      CommSemiring.mul_comm (Nat.cast (2^662 : Nat) : R)]

theorem costLimit {k cap bits : Nat} (hk : k ≤ cap) (enough : numerator cap ≤ 2^bits)
    {e : Nat} (eq : 2^e * 2^bits = 2^918) :
    (Nat.cast (2^918 : Nat) : R)⁻¹ + setupLoss R k ≤ (Nat.cast (2^e : Nat) : R)⁻¹ := by
  have low : numerator k ≤ numerator cap := by
    unfold numerator
    have le := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hk 2)
    exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_right _ le)
      (Nat.mul_le_mul_right _ le)) _
  have h := natLe (R := R) (Nat.le_trans low enough)
  rw [← scaled,← scale eq (Nat.pow_pos (by decide))] at h
  have r := OrderedRing.mul_le_mul_of_nonneg_left h (nonnegInv (2^918))
  rw [← Semiring.mul_assoc,← Semiring.mul_assoc,cancelInv _ (by decide +kernel),
    Semiring.one_mul,Semiring.one_mul] at r
  exact r

variable {q t k : Nat} (g : Strategy b R q t k)

theorem capped (hq : q ≤ 2^125) (ht : t ≤ 2^104) (hk : k ≤ 2^60) :
    seeded g ≤ ordinarySuccess g + 2 * decision g + pairSuccess g +
      (Nat.cast (2^133 : Nat) : R)⁻¹ := by
  have h := seededReduction g hq ht
  rw [Semiring.add_assoc _ _ (setupLoss R k)] at h
  exact Preorder.le_trans h (OrderedAdd.add_le_add (Preorder.le_refl _)
    (costLimit (bits := 785) hk (by decide +kernel) (by decide +kernel)))

theorem large (hq : q ≤ 2^125) (ht : t ≤ 2^104) (hk : k ≤ 2^125) :
    seeded g ≤ ordinarySuccess g + 2 * decision g + pairSuccess g +
      (Nat.cast (2^3 : Nat) : R)⁻¹ := by
  have h := seededReduction g hq ht
  rw [Semiring.add_assoc _ _ (setupLoss R k)] at h
  exact Preorder.le_trans h (OrderedAdd.add_le_add (Preorder.le_refl _)
    (costLimit (bits := 915) hk (by decide +kernel) (by decide +kernel)))

#print axioms scaled
#print axioms costLimit
#print axioms capped
#print axioms large
end
end LatticePost.Seeded
