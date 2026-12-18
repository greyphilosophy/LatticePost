import Hardness.PaidBlocks

/-!
Integer facts used for the probability gap. Only the final expansion
can need an unbounded tail. A paired path charges two outside prefixes
and one copy of each classical service transcript. The path expansion
and the conjugate-circuit interpretation remain separate obligations.
-/
namespace LatticePost.FiniteGap
open Lean.Grind
set_option exponentiation.threshold 42000

def fixedBits : Nat := 256 + 8*(128 + 30*1023 + 11*500 + 64 + 64 + 48 + 256)
def readBits : Nat := 2 * 8 * 65535
def trialBits : Nat := 1325*32 + 8*(64 + 48 + 256)
def bits (w r t : Nat) := fixedBits + w + readBits*r + trialBits*t

def productTo : Nat → Nat
  | 0 => 1
  | k+1 => productTo k * (208+k)

theorem prefixDivides {j k : Nat} (le : j ≤ k) : productTo j ∣ productTo k := by
  induction k with
  | zero => have : j = 0 := by omega
            subst j; exact Nat.dvd_refl _
  | succ k ih =>
    by_cases h : j = k+1
    · subst j; exact Nat.dvd_refl _
    · rw [productTo]
      exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _

theorem tailSize : 2^384 ≤ productTo 49 ∧ productTo 49 < 2^385 := by decide +kernel

theorem denominatorBits {w r t : Nat} (budget : FullColumn.original w r t ≤ 2^128) :
    bits w r t + 385 ≤ 2^128 + 294641 := by
  unfold bits fixedBits readBits trialBits
  unfold FullColumn.original at budget
  omega

private theorem evenSquare (u : Nat) (h : u*u % 2 = 0) : u % 2 = 0 := by
  rw [Nat.mul_mod] at h
  by_cases k : u % 2 = 0
  · exact k
  · have v : u % 2 = 1 := by omega
    rw [v] at h
    omega

theorem irrational (a b : Nat) (eq : a*a = 2*(b*b)) : a = 0 ∧ b = 0 := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases bz : b = 0
    · subst b
      simp at eq
      exact ⟨Or.elim (Nat.mul_eq_zero.mp eq) id id,rfl⟩
    have ha : a % 2 = 0 := evenSquare a (by rw [eq]; omega)
    let c := a / 2
    have ac : a = 2*c := by unfold c; omega
    have bc : b*b = 2*(c*c) := by
      rw [ac] at eq
      have z : 2*c*(2*c) = 4*(c*c) := by grind
      omega
    have hb : b % 2 = 0 := evenSquare b (by rw [bc]; omega)
    let d := b / 2
    have bd : b = 2*d := by unfold d; omega
    have cd : c*c = 2*(d*d) := by
      rw [bd] at bc
      have z : 2*d*(2*d) = 4*(d*d) := by grind
      omega
    obtain ⟨_,z⟩ := ih d (by unfold d; omega) c cd
    omega

theorem nonzeroNorm (a b : Int) (nz : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ (a*a - 2*(b*b)).natAbs := by
  apply Int.natAbs_pos.mpr
  intro h
  have eq : a*a = 2*(b*b) := by omega
  have j := congrArg Int.natAbs eq
  simp only [Int.natAbs_mul,show Int.natAbs 2 = 2 from rfl] at j
  obtain ⟨za,zb⟩ := irrational _ _ j
  have := Int.natAbs_eq_zero.mp za
  have := Int.natAbs_eq_zero.mp zb
  omega

variable {R : Type} [Field R] [LinearOrder R] [OrderedRing R]
omit [LinearOrder R] [OrderedRing R] in
theorem normIdentity (a b x : R) (square : x*x = 2) :
    (a + b*x)*(a - b*x) = a*a - 2*(b*b) := by
  rw [show (a+b*x)*(a-b*x) = a*a - (x*x)*(b*b) by grind,square]

-- g is the absolute deviation from 1/2, h the conjugate deviation.
theorem separation (D g h : R) (pos : 0 ≤ g) (maxConjugate : 2*h ≤ 1)
    (norm : 1 ≤ (D*g)*(D*h)) : 2 ≤ D*D*g := by
  have sq : 0 ≤ D^2 := OrderedRing.sq_nonneg
  have s := OrderedRing.mul_nonneg sq pos
  have v := OrderedRing.mul_le_mul_of_nonneg_left maxConjugate s
  grind

#print axioms prefixDivides
#print axioms tailSize
#print axioms denominatorBits
#print axioms irrational
#print axioms nonzeroNorm
#print axioms normIdentity
#print axioms separation
end LatticePost.FiniteGap
