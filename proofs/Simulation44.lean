import Peak44

/-! Adaptive classical signing-distribution bound with a uniform expanded
matrix and random challenge table. It compares complete test outcomes. -/

namespace LatticePost.Sign44
open PointMass
open Classical
open ClassicalGame (Fits score gap real ways charge gapSum fixedSetup)
open scoped Lean.Grind
noncomputable section
set_option exponentiation.threshold 8000

def rolls (t : Nat) := ways bundles.xs seeds.xs t
def population (t : Nat) := setups.xs.length * (tableCount * rolls t)
def wins (s : Matrix → Action) (p : Matrix → Test) (t : Nat) :=
  total setups.xs fun a => total tables.xs (score bundles.xs seeds.xs (s a) (p a) t)

theorem positivePopulation (t : Nat) : 0 < population t := by
  have a : 0 < setups.xs.length := by rw [setups.size]; exact Nat.pow_pos (by decide)
  have v : 0 < seeds.xs.length := by rw [seeds.size]; exact Nat.pow_pos (by decide)
  exact Nat.mul_pos a (Nat.mul_pos tablePositive (Nat.pow_pos (Nat.mul_pos nonempty v)))

private theorem cancel {d n b l k c r : Nat} (pos : 0 < d)
    (localSum : b*d ≤ l*(k*c)) (avg : l*r < n*d) : b*r ≤ n*k*c := by
  apply Nat.le_of_mul_le_mul_right (c := d) _ pos
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ localSum)
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt avg))
  exact Nat.le_of_eq (by ac_rfl)

/-- Divide by population(t) times 2^2280. Q includes final verification.
    Each path spends at most t fresh attempts across all profiles. -/
theorem simulation (sk : Matrix → Secrets) (f : Matrix → Expand)
    (p : Matrix → Test) (q t : Nat) (fit : ∀ a, Fits (p a) q t) :
    gap (wins (fun a => real (honest a (sk a) (f a))) p t)
      (wins (fun a => simulated a (relation a (sk a)) (f a)) p t) * 2^2280 ≤
        population t * charge q t := by
  unfold population
  refine cancel nonempty ?_ averagePeak
  unfold wins
  apply Nat.le_trans (Nat.mul_le_mul_right _ (gapSum _ _ _))
  rw [scale,scale]
  apply monotone
  intro a
  have eq := funext (scoreEq a (sk a) (f a) (p a) t)
  rw [← eq]
  apply Nat.le_trans (fixedSetup tables seeds bundles.xs (honest a (sk a) (f a))
    (peak a) (atoms a) (p a) q t (fit a))
  have order (i j k l : Nat) : i*(j*(k*l)) = l*(i*j*k) := by ac_rfl
  exact Nat.le_of_eq (order tableCount (rolls t) (charge q t) (peak a))

/-- Example with separate budgets for classical reads and signing attempts.
    Neither budget is a bound on the cost of forging. -/
theorem exampleBudget {q t : Nat} (queries : q ≤ 2^128) (tries : t ≤ 2^128) :
    charge q t * 2^2022 < 2^2280 := by
  have h : charge q t ≤ charge (2^128) (2^128) :=
    Nat.mul_le_mul tries (Nat.add_le_add (Nat.mul_le_mul_left _ queries) tries)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h) (by decide +kernel)

/-- Direct bound on the difference in binary event probabilities,
    cross-multiplied by the common, positive population. -/
theorem signingSimulation (sk : Matrix → Secrets) (f : Matrix → Expand)
    (p : Matrix → Test) (q t : Nat) (fit : ∀ a, Fits (p a) q t)
    (queries : q ≤ 2^128) (tries : t ≤ 2^128) :
    gap (wins (fun a => real (honest a (sk a) (f a))) p t)
      (wins (fun a => simulated a (relation a (sk a)) (f a)) p t) * 2^2022 <
        population t := by
  apply Nat.lt_of_mul_lt_mul_right (a := 2^2280)
  rw [Nat.mul_right_comm]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (simulation sk f p q t fit))
  rw [Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (exampleBudget queries tries) (positivePopulation t)

#print axioms signingSimulation
#print axioms positivePopulation
#print axioms simulation
#print axioms exampleBudget

end
end LatticePost.Sign44
