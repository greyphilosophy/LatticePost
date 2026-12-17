import Overlay
import Theorem2

/-!
The classical fresh-message inequality of §7. All four probabilities
refer to explicit games. Hardness and computational costs are separate.
-/
namespace LatticePost.Forgery
open ClassicalGame PointMass Transform Bounds
open Classical
noncomputable section
set_option exponentiation.threshold 30000

variable {qH qS : Nat}

def play (g : Game qH qS) (a : Matrix) (t : Relation) (e : Event) : Client :=
  client a t g.challenge (g.digest a t) e [] (g.strategy a t)

def world (g : Game qH qS) (x : Witness) : Environment where
  sk _ := Recovery.secrets x
  challenge _ := g.challenge
  client a := play g a (Recovery.sampleRelation a x) .forgery

theorem fits (g : Game qH qS) (x : Witness) (a : Matrix) :
    Within ((world g x).client a) (qH+1) qS :=
  budgetClient _ _ _ _ _ _ _ _ _ (g.budget a _)

/-- The scoring rule is fixed before sampling the original oracle.
    The target judge can check its answer against the original table.
    The strategy itself receives only the current replies. -/
def experiment (g : Game qH qS) (a : Matrix) (t : Relation) (event : Oracle → Event) : Nat :=
  total tables.xs fun base =>
    score draws.xs seeds.xs (simulate a (Recovery.full t) g.challenge)
      (expand 512 (play g a t (event base))) (512*qS) base

/-- The public MLWE test runs the simulated forgery experiment once. -/
def decision (g : Game qH qS) (a : Matrix) (t : Relation) : Nat :=
  experiment g a t (fun _ => .forgery)

theorem structuredEq (g : Game qH qS) (x : Witness) :
    simWins qS (world g x) =
      total setups.xs (fun a => decision g a (Recovery.sampleRelation a x)) := by
  unfold simWins simulated wins
  apply congrArg (total setups.xs)
  funext a
  unfold decision experiment
  rw [Recovery.fullSample]
  rfl

def honestCount (g : Game qH qS) : Nat :=
  total (tuples 2816 9).xs fun x => honestWins qS (world g x)

def structuredCount (g : Game qH qS) : Nat :=
  total (tuples 2816 9).xs fun x =>
    total setups.xs fun a => decision g a (Recovery.sampleRelation a x)

def uniformCount (g : Game qH qS) : Nat :=
  total setups.xs fun a => total (tuples 1536 8380417).xs (decision g a)

def trials (gs : List (Game qH qS)) : Nat :=
  gs.length * (9^2816 * population (512*qS))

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
    (fun x _ => perEnvironment (world g x) qH qS (fits g x))
  rw [(tuples 2816 9).size] at h
  simp only [structuredEq] at h
  exact h

theorem simulation (gs : List (Game qH qS)) (pos : 0 < gs.length) :
    claimed (gap (total gs honestCount) (total gs structuredCount)) (trials gs)
      (charge (qH+1) (512*qS)) :=
  mixing gs pos _ _ _ _ (Nat.mul_pos (Nat.pow_pos (by decide)) (populationPositive _))
    (fun g _ => perGame g)

/-- Sample a uniform six-column block matrix (a,b). Both reductions use
    t = -b in the simulator. Only the original oracle judges self-targets. -/
def blocks := product setups (tuples 1536 8380417)

def collisionCount (g : Game qH qS) : Nat :=
  total blocks.xs fun ab => experiment g ab.1 (neg ab.2) (fun _ => .collision)

def targetCount (g : Game qH qS) : Nat :=
  total blocks.xs fun ab => experiment g ab.1 (neg ab.2) (.target ab.2)

theorem fixedSplit (g : Game qH qS) (a : Matrix) (b : Relation) :
    decision g a (neg b) = experiment g a (neg b) (fun _ => .collision) +
      experiment g a (neg b) (.target b) := by
  unfold decision experiment
  rw [← plus]
  apply congrArg (total tables.xs)
  funext base
  exact overlaySplit a b g.challenge (g.digest a (neg b)) [] (g.strategy a (neg b))
    base base (initial _ _) draws.xs seeds.xs (512*qS)

/-- The uniform MLWE experiment is the sum of the two success counts.
    The permutation of the last column costs no probability. -/
theorem uniformSplit (g : Game qH qS) :
    uniformCount g = collisionCount g + targetCount g := by
  have swap : total blocks.xs (fun ab => decision g ab.1 (neg ab.2)) = uniformCount g := by
    unfold blocks uniformCount
    rw [prodSum]
    apply congrArg (total setups.xs)
    funext a
    exact reindex _ neg neg negNeg negNeg (decision g a)
  rw [← swap,collisionCount,targetCount,← plus]
  apply congrArg (total blocks.xs)
  funext ab
  exact fixedSplit g ab.1 ab.2

theorem mixedSplit (gs : List (Game qH qS)) :
    total gs uniformCount = total gs collisionCount + total gs targetCount := by
  rw [← plus]
  exact congrArg (total gs) (funext uniformSplit)

/-- Absolute difference in acceptance probabilities of the same decision
    rule on the two input distributions, multiplied by the common size. -/
def advantage (gs : List (Game qH qS)) : Nat :=
  gap (total gs structuredCount * 8380417^1536) (total gs uniformCount * 9^2816)

/-- The population for both reductions includes the full uniform block. -/
theorem commonDenominator (gs : List (Game qH qS)) :
    trials gs * 8380417^1536 =
      (gs.length * (blocks.xs.length * (tableCount * tapes (512*qS)))) *
        (tuples 2816 9).xs.length := by
  unfold trials population
  rw [blocks.size,setups.size,(tuples 2816 9).size]
  have swap (a w p r c : Nat) : a * (w * (p*c)) * r = a * (p*r*c) * w := by ac_rfl
  exact swap _ _ _ _ _

/-- Theorem 3, classical part. Divide by N R where N = trials gs and
    R = 8380417^1536. After removing the distinguishing advantage and
    each solver's success probability, the positive excess is bounded
    by the same simulation loss as in Theorem 1. -/
theorem classicalForgery (gs : List (Game qH qS)) (pos : 0 < gs.length) :
    claimed (total gs honestCount * 8380417^1536 -
        (advantage gs + total gs collisionCount * 9^2816 + total gs targetCount * 9^2816))
      (trials gs * 8380417^1536) (charge (qH+1) (512*qS)) := by
  apply Recovery.rescale (simulation gs pos) (Nat.pow_pos (by decide))
  apply Nat.sub_le_iff_le_add.mpr
  rw [Nat.add_assoc (advantage gs),← Nat.add_mul,← mixedSplit,← Nat.add_assoc]
  exact Recovery.transfer (Nat.le_refl (total gs uniformCount))

theorem numericalForgery (gs : List (Game qH qS)) (pos : 0 < gs.length) :
    total gs honestCount * 8380417^1536 * 2^2303 ≤
      (advantage gs + total gs collisionCount * 9^2816 +
        total gs targetCount * 9^2816) * 2^2303 +
        trials gs * 8380417^1536 * charge (qH+1) (512*qS) := by
  have h := numericalCorollary (classicalForgery gs pos)
  rw [Nat.sub_mul] at h
  exact Nat.sub_le_iff_le_add'.mp h

#print axioms structuredEq
#print axioms uniformSplit
#print axioms commonDenominator
#print axioms classicalForgery
#print axioms numericalForgery

end
end LatticePost.Forgery
