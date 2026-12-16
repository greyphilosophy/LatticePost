import Distinguisher

/-!
The classical key-recovery reduction of §7. Counts always refer to
independent finite draws. The MLWE term is the actual gap of one public
test on two distributions, with both denominators multiplied out.
-/
namespace LatticePost.Recovery
open ClassicalGame PointMass Bounds
noncomputable section
set_option exponentiation.threshold 30000

variable {qH qS : Nat}

def honestCount (g : Game qH qS) : Nat :=
  total (tuples 2816 9).xs fun x => honestWins qS (world g x)

/-- One fixed choice of auxiliary functions and strategy coins.
    Average over the entire short-pair space, including repeated images. -/
theorem perGame (g : Game qH qS) :
    claimed (gap (honestCount g) (structuredCount g)) (9^2816 * population (512*qS))
      (charge (qH+1) (512*qS)) := by
  have pos : 0 < (tuples 2816 9).xs.length := by
    rw [(tuples 2816 9).size]
    exact Nat.pow_pos (by decide)
  have h := mixing (tuples 2816 9).xs pos
    (fun x => honestWins qS (world g x))
    (fun x => simWins qS (world g x))
    _ _ (populationPositive (512*qS))
    (fun x _ => perEnvironment (world g x) qH qS (worldBudget g x))
  rw [(tuples 2816 9).size] at h
  simp only [structuredEq] at h
  exact h

/-- N is the number of draws in the real or structured experiment.
    The uniform experiment replaces W short pairs with R full relations. -/
def trials (gs : List (Game qH qS)) : Nat :=
  gs.length * (9^2816 * population (512*qS))

/-- Absolute decision advantage multiplied by N R. Structured successes
    have weight R and uniform successes have weight W. -/
def advantage (gs : List (Game qH qS)) : Nat :=
  gap (total gs structuredCount * 8380417^1536) (total gs uniformCount * 9^2816)

theorem simulation (gs : List (Game qH qS)) (pos : 0 < gs.length) :
    claimed (gap (total gs honestCount) (total gs structuredCount)) (trials gs)
      (charge (qH+1) (512*qS)) :=
  mixing gs pos _ _ _ _ (Nat.mul_pos (Nat.pow_pos (by decide)) (populationPositive _))
    (fun g _ => perGame g)

theorem uniform (gs : List (Game qH qS)) : total gs uniformCount ≤ trials gs :=
  boundSum _ _ _ uniformBound

/-- Cross multiplication for three experiments. H and L have N draws,
    and U has N R / W draws. U ≤ N comes from counting the possible images. -/
theorem transfer {H L U N W R : Nat} (h : U ≤ N) :
    H*R ≤ gap H L * R + gap (L*R) (U*W) + N*W := by
  have a : H ≤ gap H L + L := by unfold gap; omega
  have b := Nat.mul_le_mul_right R a
  rw [Nat.add_mul] at b
  have c : L*R ≤ gap (L*R) (U*W) + U*W := by unfold gap; omega
  have d := Nat.mul_le_mul_right W h
  omega

private theorem rescale {d n k r u : Nat} (h : claimed d n k)
    (pos : 0 < r) (le : u ≤ d*r) : claimed u (n*r) k := by
  refine ⟨Nat.mul_pos h.1 pos,Nat.le_trans le (Nat.mul_le_mul_right _ h.2.1),?_⟩
  calc
    u^2 * den ≤ (d*r)^2 * den := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le 2)
    _ = (d^2 * den) * r^2 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ ((n*k)^2 * (2*num)) * r^2 := Nat.mul_le_mul_right _ h.2.2
    _ = (n*r*k)^2 * (2*num) := by
      rw [Nat.mul_right_comm n r k,Nat.mul_pow (n*k)]
      ac_rfl

/-- Theorem 2, classical part. After subtracting the actual MLWE advantage
    and the uniform counting term (truncating at zero), the remaining
    success probability is at most the simulation error. The common
    denominator is N R. No MLWE hardness assumption is required here. -/
theorem classicalKeyRecovery (gs : List (Game qH qS)) (pos : 0 < gs.length) :
    claimed (total gs honestCount * 8380417^1536 -
        (advantage gs + trials gs * 9^2816))
      (trials gs * 8380417^1536) (charge (qH+1) (512*qS)) := by
  apply rescale (simulation gs pos) (Nat.pow_pos (by decide))
  apply Nat.sub_le_iff_le_add.mpr
  rw [← Nat.add_assoc]
  exact transfer (uniform gs)

/-- The two different sampling laws really have a common denominator
    after weighting. This uses the sizes of the enumerations in the games. -/
theorem commonDenominator (gs : List (Game qH qS)) :
    trials gs * 8380417^1536 =
      (gs.length * ((tuples 1536 8380417).xs.length * population (512*qS))) *
        (tuples 2816 9).xs.length := by
  rw [(tuples 1536 8380417).size,(tuples 2816 9).size]
  have swap (a b c d : Nat) : a * (b*c) * d = a * (d*c) * b := by ac_rfl
  exact swap _ _ _ _

/-- A numerical form without truncated subtraction. Divide both sides
    by N R 2^2303 to read the three terms as probabilities. -/
theorem numericalRecovery (gs : List (Game qH qS)) (pos : 0 < gs.length) :
    total gs honestCount * 8380417^1536 * 2^2303 ≤
      (advantage gs + trials gs * 9^2816) * 2^2303 +
        trials gs * 8380417^1536 * charge (qH+1) (512*qS) := by
  have h := numericalCorollary (classicalKeyRecovery gs pos)
  rw [Nat.sub_mul] at h
  exact Nat.sub_le_iff_le_add'.mp h

theorem countingTerm : 9^2816 * 2^26399 < 8380417^1536 := by decide +kernel

#print axioms perGame
#print axioms commonDenominator
#print axioms classicalKeyRecovery
#print axioms numericalRecovery
#print axioms countingTerm

end
end LatticePost.Recovery
