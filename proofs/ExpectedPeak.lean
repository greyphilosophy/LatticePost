import FiberMoment

/-! Bound the expectation of the maximum fiber, rather than replacing
    this random maximum by the mean size of an individual fiber. -/
namespace LatticePost.Fork
open ClassicalGame PointMass ClassicalStep
open Classical
noncomputable section

open scoped Lean.Grind
namespace Ideal
variable {A V Y : Type} {n m d : Nat}

private theorem positiveFourth (z : Int) : ((z.toNat^4 : Nat) : Int) ≤ z^4 := by
  rw [Int.natCast_pow]
  rcases Int.le_total 0 z with h|h
  · rw [Int.toNat_of_nonneg h]
    exact Int.le_refl _
  · rw [Int.toNat_of_nonpos h]
    have e : 0 ≤ z^2 := by
      have := Int.mul_nonneg (show 0 ≤ -z by omega) (show 0 ≤ -z by omega)
      grind -cutsat
    have := Int.mul_nonneg e e
    grind -cutsat

variable (vs : Space V m) (ys : Space Y d) (fs : Space (Table V Y) n)

include ys in
theorem upperTail (y : Y) (small : d ≤ m) :
    total fs.xs (fun f => (d * countAt vs y f - m)^4) ≤ n * (8 * m^2 * d^2) := by
  apply Int.ofNat_le.mp
  rw [← castZ]
  have le (f : Table V Y) :
      (((d * countAt vs y f - m)^4 : Nat) : Int) ≤ (bias vs d y f)^4 := by
    have h := positiveFourth (bias vs d y f)
    rw [bias,← Int.natCast_mul,Int.toNat_sub] at h
    exact h
  apply Int.le_trans (leZ _ le)
  simpa only [Int.natCast_mul,Int.natCast_pow] using fourthZ vs ys fs y small

def deviation (size : Nat) (f : Table V Y) := size * maxBucket vs f - m

private theorem largestBound (r : A → Nat) (xs : List A) (k : Nat)
    (h : ∀ a, (d*r a - m)^4 ≤ k) : (d*largest r xs - m)^4 ≤ k := by
  induction xs with
  | nil => simp [largest]
  | cons a xs ih =>
    rw [largest]
    rcases Nat.le_total (r a) (largest r xs) with le|le
    · rw [Nat.max_eq_right le]; exact ih
    · rw [Nat.max_eq_left le]; exact h a

theorem deviationLe (f : Table V Y) :
    (deviation vs d f)^4 ≤ total ys.xs (fun y => (d * countAt vs y f - m)^4) := by
  apply largestBound
  intro v
  exact termLe _ (fun y => (d * countAt vs y f - m)^4) (ys.all (f v))

include ys in
theorem maxFourth (small : d ≤ m) :
    total fs.xs (fun f => (deviation vs d f)^4) ≤ d * (n * (8 * m^2 * d^2)) := by
  apply Nat.le_trans (monotone fs.xs (deviationLe vs ys))
  rw [commute]
  have h := boundSum ys.xs _ _ (fun y => upperTail vs ys fs y small)
  rwa [ys.size] at h

theorem fourthSum (xs : List A) (r : A → Nat) :
    (total xs r)^4 ≤ xs.length^3 * total xs (fun a => (r a)^4) := by
  have h := Nat.pow_le_pow_left (squareSum xs r) 2
  rw [← Nat.pow_mul,Nat.mul_pow] at h
  have t := squareSum xs (fun a => (r a)^2)
  simp only [← Nat.pow_mul] at t
  apply Nat.le_trans h
  apply Nat.le_trans (Nat.mul_le_mul_left _ t)
  rw [← Nat.mul_assoc]
  exact Nat.le_refl _

include ys

theorem scaledDeviation (small : d ≤ m) (r : Nat) (enough : 8*d^3*r^4 ≤ m^2) :
    total fs.xs (deviation vs d) * r ≤ n * m := by
  apply (Nat.pow_le_pow_iff_left (n := 4) (by decide)).mp
  have le := fourthSum fs.xs (deviation vs d)
  rw [fs.size] at le
  rw [Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans le
    (Nat.mul_le_mul_left _ (maxFourth vs ys fs small))))
  calc
    _ = n^4 * m^2 * (8*d^3*r^4) := by grind -cutsat
    _ ≤ n^4 * m^2 * m^2 := Nat.mul_le_mul_left _ enough
    _ = (n*m)^4 := by grind -cutsat

/-- For a uniformly sampled map from M seeds to D outputs, if
    8 D³ r⁴ ≤ M², the expected maximum mass is at most (1+1/r)/D.
    The conclusion controls an average over maps, not every map. -/
theorem expectedPeak (small : d ≤ m) (r : Nat) (enough : 8*d^3*r^4 ≤ m^2) :
    d * r * total fs.xs (maxBucket vs) ≤ n * m * (r+1) := by
  have one (f : Table V Y) :
      d * maxBucket vs f ≤ deviation vs d f + m := by unfold deviation; omega
  have le := monotone fs.xs one
  rw [← scaleL,plus,constant,fs.size] at le
  rw [Nat.mul_right_comm d r]
  apply Nat.le_trans (Nat.mul_le_mul_right _ le)
  rw [Nat.add_mul,Nat.mul_succ,Nat.add_comm]
  exact Nat.add_le_add_left (scaledDeviation vs ys fs small r enough) _

#print axioms maxFourth
#print axioms expectedPeak

end Ideal

end
end LatticePost.Fork
