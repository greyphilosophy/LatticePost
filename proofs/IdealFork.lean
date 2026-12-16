import TightFork
import ExpectedPeak
import IdealExpansion

/-! The numerical consequence for ideal independent uniform expansion.
    This model is optional. The generic tight bound uses the actual
    maximum fiber of the modeled expansion. -/
namespace LatticePost.Fork
open ClassicalGame PointMass ClassicalStep
open Classical
noncomputable section
open Transform Bounds Forgery
set_option exponentiation.threshold 30000

open scoped Lean.Grind
namespace Ideal

/-- Pascal's recurrence also satisfies the multiplicative identity. -/
private theorem ratio (n k : Nat) :
    choose n (k+1) * (k+1) + choose n k * k = choose n k * n := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      rw [choose,choose,choose]
      rw [choose] at h
      grind -cutsat
    | succ k =>
      have h := ih k
      have j := ih (k+1)
      rw [choose,choose]
      grind -cutsat

private def fast (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => fast n k * (n-k) / (k+1)

private theorem fastEq (n k : Nat) : fast n k = choose n k := by
  induction k with
  | zero => rw [fast,choose]
  | succ k ih =>
    rw [fast,ih,Nat.mul_sub]
    have h := ratio n k
    rw [← h,Nat.add_sub_cancel]
    exact Nat.mul_div_cancel _ (by omega)

def D := 2^49 * choose 256 49
def R := 2^22
def M := 256^48

/-- All comparisons reduce to exact integers in the Lean kernel. -/
theorem parameters :
    D ≤ M ∧ 8*D^3*R^4 ≤ M^2 ∧ 2^225 * (R+1) < D*R ∧ D < 2^226 := by
  unfold D R M
  rw [← fastEq]
  decide +kernel

variable {qH qS n : Nat}

abbrev Map49 := Table Seeds Output

/-- The strategy may depend on the whole expansion map. What matters
    is equality of the actual polynomials on every pair of seeds. -/
structure Family (qH qS : Nat) where
  game : Map49 → Game qH qS
  faithful : ∀ f u v,
    imageOf (game f).challenge u = imageOf (game f).challenge v ↔ f u = f v

variable (fs : Space Map49 n)

def games (families : List (Family qH qS)) :=
  families.flatMap fun a => fs.xs.map a.game

theorem bucketEq (a : Family qH qS) (f : Map49) :
    bucket (a.game f).challenge = maxBucket seeds f := by
  have e : multiplicity seeds (imageOf (a.game f).challenge) = multiplicity seeds f := by
    funext u
    unfold multiplicity
    apply eqSum
    intro v
    by_cases h : f u = f v <;> simp [collide,bit,a.faithful,h]
  unfold bucket maxBucket
  rw [e]

theorem familyPeak (a : Family qH qS) :
    D*R*total (fs.xs.map a.game) (fun g => bucket g.challenge) ≤ n*M*(R+1) := by
  rw [sumMap]
  simp only [bucketEq]
  have par := parameters
  unfold D M at par ⊢
  exact expectedPeak seeds outputs fs par.1 R par.2.1

theorem mapAverage (families : List (Family qH qS)) :
    D*R*total (games fs families) (fun g => bucket g.challenge) ≤
      (games fs families).length * M * (R+1) := by
  have le := boundSum families _ _ (familyPeak fs)
  rw [games,sumFlat,scaleL]
  simp only [List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat,
    fs.size]
  simpa only [Nat.mul_assoc] using le

theorem idealPeak (families : List (Family qH qS)) :
    D*R*peakCount (games fs families) ≤ (settings (games fs families)).length * M * (R+1) := by
  rw [peakAverage,settingsSize,Nat.mul_left_comm (D*R)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (mapAverage fs families))
  apply Nat.le_of_eq
  have e (a b c d : Nat) : a*(b*c*d) = b*a*c*d := by ac_rfl
  exact e _ _ _ _

/-- Replace an instance-specific numerator by any certified upper bound.
    Here A*k ≤ L*M*B expresses E[p_max] ≤ B/A. -/
theorem replacePeak {w q t k l a b m s : Nat} (pos : 0 < m)
    (peak : a*k ≤ l*m*b) (tight : (w*m - q*t*k)^2 ≤ s*m^2) :
    (w*a - q*t*l*b)^2 ≤ s*a^2 := by
  have first : q*t*k*a ≤ q*t*l*b*m := by
    apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_left (q*t) peak) _)
    · exact Nat.le_of_eq (by ac_rfl)
    · exact Nat.le_of_eq (by ac_rfl)
  have sub : (w*a - q*t*l*b)*m ≤ (w*m - q*t*k)*a := by
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_right_comm w a m]
    omega
  apply Nat.le_of_mul_le_mul_right (c := m^2) _ (Nat.pow_pos pos)
  rw [← Nat.mul_pow]
  apply Nat.le_trans (Nat.pow_le_pow_left sub 2)
  rw [Nat.mul_pow,Nat.mul_right_comm s (a^2)]
  exact Nat.mul_le_mul_right _ tight

/-- In the ideal model the additive term is Q (1 + 2⁻²²) / D.
    The inequality parameters.2.2.1 makes this strictly below Q / 2²²⁵. -/
theorem idealTightFork (families : List (Family qH qS)) :
    let gs := games fs families
    let l := (settings gs).length
    (total gs targetCount*(D*R) - (qH+1)*tableCount*l*(R+1))^2 ≤
      l * ((qH+1)*sisCount gs) * (D*R)^2 := by
  let gs := games fs families
  have h := tightClassicalForking gs
  rw [← Nat.mul_assoc (settings gs).length] at h
  exact replacePeak (m := 256^48) (Nat.pow_pos (by decide)) (idealPeak fs families) h

theorem idealSISForgery (families : List (Family qH qS))
    (pos : 0 < (games fs families).length) :
    let gs := games fs families
    let l := (settings gs).length
    0 < l ∧ ∃ z : Nat,
      z ≤ l * tableCount ∧
      (z * (D*R) - (qH+1)*tableCount*l*(R+1))^2 ≤
        l * ((qH+1)*sisCount gs) * (D*R)^2 ∧
      claimed (total gs honestCount * 8380417^1536 -
        (advantage gs + total gs collisionCount * 9^2816 + z * 9^2816))
        (l * tableCount * 9^2816) (charge (qH+1) (512*qS)) := by
  let gs := games fs families
  refine ⟨positive gs pos,total gs targetCount,cap gs,idealTightFork fs families,?_⟩
  rw [← commonSize]
  exact classicalForgery gs pos

#print axioms parameters
#print axioms idealPeak
#print axioms idealTightFork
#print axioms idealSISForgery

end Ideal

end
end LatticePost.Fork
