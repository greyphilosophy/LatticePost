import OrdinaryComparison

/-! An alternative reference experiment gives the reader the true full
    public relation. This is stronger input than the FIPS public encoding.
    No uniform-key substitution is needed in this experiment. -/
namespace LatticePost.Ordinary
open Classical PointMass ClassicalGame Transform Bounds Forgery
noncomputable section
set_option exponentiation.threshold 42000

variable {q s : Nat}

def onKeys (test : Matrix → Relation → Nat) :=
  total (tuples 2816 9).xs fun x =>
    total setups.xs fun a => test a (Recovery.sampleRelation a x)

def expanded (g : Case q s) := onKeys (fullScore g)
def digestOnKeys (g : Case q s) :=
  onKeys (fun a t => experiment (model g) a t (fun _ => .collision))

theorem fullBound (g : Case q s) (a : Matrix) (t : Relation) (cs : Fork.Coins)
    (base : Oracle) : (Fork.reads base (withColumn g a t cs)).length ≤ q := by
  have fit := fitCompile (fun _ => false) (g.digest a (compress t)) []
    (g.strategy a (compress t)) q s (512*s) (g.budget a _) (Nat.le_refl _)
  exact readCap (simulate a (Recovery.full t) g.challenge) _ _ cs id _ _ fit base

theorem fixed (g : Case q s) (a : Matrix) (t : Relation) :
    decision (model g) a t =
      experiment (model g) a t (fun _ => .collision) + fullScore g a t := by
  have h := fixedSplit (model g) a (neg t)
  rw [← givenEq,negNeg] at h
  exact h

theorem structuredSplit (gs : List (Case q s)) :
    total (games gs) structuredCount = total gs digestOnKeys + total gs expanded := by
  rw [games,sumMap,← plus]
  apply Fork.eqSum
  intro g
  unfold structuredCount digestOnKeys expanded onKeys
  rw [← plus]
  apply Fork.eqSum
  intro x
  rw [← plus]
  exact Fork.eqSum _ (fun a => fixed g a _)

/-- All counts have denominator trials (games gs). The entire difference
    between honest wins and the two scores has the simulation bound. -/
theorem fullComparison (gs : List (Case q s)) (pos : 0 < gs.length) :
    gap (total (games gs) honestCount) (total gs digestOnKeys + total gs expanded) *
      2^2303 ≤ trials (games gs) * charge (q+1) (512*s) := by
  rw [← structuredSplit]
  exact numericalCorollary (simulation _ (by rw [games,List.length_map]; exact pos))

/-- Coupling principle only. An external setup might provide a value
    that sometimes differs from the true column. Charge one failure
    before using the reader. No way of realizing such a setup is assumed. -/
theorem setupLoss {X : Type} (runs : List X) (correct supplied : X → Relation)
    (win : X → Relation → Bool) :
    total runs (fun x => bit (win x (correct x) = true)) ≤
      total runs (fun x => bit (win x (supplied x) = true)) +
      total runs (fun x => bit (correct x ≠ supplied x)) := by
  rw [← plus]
  apply monotone
  intro x
  by_cases h : correct x = supplied x
  · rw [h]
    exact Nat.le_add_right _ _
  · have k : bit (correct x ≠ supplied x) = 1 := by rw [bit,if_pos h]
    rw [k]
    unfold bit
    split <;> omega

#print axioms fullBound
#print axioms structuredSplit
#print axioms fullComparison
#print axioms setupLoss

end
end LatticePost.Ordinary
