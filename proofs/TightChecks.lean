import ForkChecks
import WordExpansion

/-! Small checks of the tightened loss, including a counterexample to
    using the average collision probability as a bound for a chosen seed. -/
namespace LatticePost.Fork
open ClassicalGame PointMass ClassicalStep
open Classical
noncomputable section

namespace Checks

/-- Only six of the old twelve collision charges survive after restricting
    to the point selected by a first-run win. Counts on the right are in
    ordered table pairs, converted from seed counts by multiplying by 4/2. -/
theorem chargeComparison :
    total bits.xs (badAt tables2 adaptive id) = 12 ∧
    4 * total tables2.xs (selectedMass bits tag2 id) = 6 * 2 ∧
    joint tables2 adaptive tag2 bits = 6 := by
  refine ⟨exactCounts.2.2,?_,exactCounts.2.1⟩
  simp [total,tables2,allTables,bits,selectedMass,tag2,run,adaptive,multiplicity,collide,bit]

/-- There are two constant maps and two permutations. The mean of the
    four maxima is 3/4, even though a single output has mean mass 1/2. -/
theorem randomMaps :
    total tables2.xs (maxBucket bits) = 6 ∧
    maxBucket bits id = 1 ∧ maxBucket bits (fun _ => false) = 2 := by
  simp [total,tables2,allTables,bits,maxBucket,multiplicity,largest,collide,bit]

def three : Space (Fin 3) 3 := ⟨[0,1,2],rfl,by decide,by decide⟩
def one : Space Unit 1 := ⟨[()],rfl,by decide,by simp⟩
def tiny : Space (Table Unit (Fin 3)) 3 :=
  relabel three (fun v _ => v) (fun h => h ()) (fun _ => rfl) (by intro h; funext u; cases u; rfl)

def biased (v : Fin 3) : Bool := decide (v ≠ 2)
def common : Tree Unit (Fin 3) (Option Unit) :=
  .ask () fun v => .stop (if biased v then some () else none)
def name (h : Table Unit (Fin 3)) := run h common

/-- The only winning output is the more likely one. No double win
    has different outputs, so the extraction premise allows zero solves. -/
theorem noExtraction : Extracts common name biased (fun _ _ => 0) := by
  intro h g x first second ne
  cases x
  have a : biased (h ()) = true := by simpa [name,run,common] using first
  have b : biased (g ()) = true := by simpa [name,run,common,newReply] using second
  exact False.elim (ne (a.trans b.symm))

/-- One query, P(win) = 2/3, P(solve) = 0 and κ = 5/9. Substituting
    κ for p_max in the additive term would incorrectly imply 2/3 ≤ 5/9. -/
theorem biasedCounts :
    total tiny.xs (won name) = 2 ∧ maxBucket three biased = 2 ∧
    pairsEqual three biased = 5 ∧
    3 * total tiny.xs (won name) > pairsEqual three biased := by
  simp [tiny,relabel,three,total,won,name,common,run,bit,maxBucket,largest,
    multiplicity,pairsEqual,collide,biased] <;> decide

theorem sharp :
    (total tiny.xs (won name)*3 - 1*3*maxBucket three biased)^2 ≤
      1 * double tiny (fun _ _ => 0)*3^2 := by
  apply tightFork tiny three common name biased (fun _ _ => 0) one 1
    (by decide) _ _ noExtraction
  · intro h; simp [reads,common]
  · intro h x _; cases x; simp [reads,common]

#print axioms chargeComparison
#print axioms randomMaps
#print axioms noExtraction
#print axioms biasedCounts
#print axioms sharp

end Checks

end
end LatticePost.Fork
