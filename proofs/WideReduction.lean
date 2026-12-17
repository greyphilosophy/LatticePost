import WideSimulation
import Theorem2

/-!
Common MLWE transition. One decision experiment runs exactly the same
test on both distributions, using only the supplied relation and matrix.
-/
namespace LatticePost.Wide
open PointMass ClassicalGame Bounds Recovery
noncomputable section
set_option exponentiation.threshold 30000

structure Model (G : Type) (q n : Nat) where
  challenge : G → Expand
  test : G → Matrix → Relation → Wide.Test
  budget : ∀ g a t, Fits (test g a t) q n

namespace Model
variable {G : Type} {q n : Nat} (r : Model G q n)

def decision (g : G) (a : Matrix) (t : Relation) : Nat :=
  total tables.xs (score bundles.xs seeds.xs (Wide.simulated a (full t) (r.challenge g))
    (r.test g a t) n)

def realCount (g : G) :=
  total (tuples 2816 9).xs fun x =>
    Wide.wins (fun a => real (Wide.honest a (secrets x) (r.challenge g)))
      (fun a => r.test g a (sampleRelation a x)) n

def structured (g : G) :=
  total (tuples 2816 9).xs fun x =>
    total setups.xs fun a => r.decision g a (sampleRelation a x)

def uniform (g : G) :=
  total setups.xs fun a => total (tuples 1536 8380417).xs (r.decision g a)

theorem perGame (g : G) :
    gap (r.realCount g) (r.structured g) * 2^2301 ≤ 9^2816 * (Wide.population n * charge q n) := by
  unfold realCount structured
  apply Nat.le_trans (Nat.mul_le_mul_right _ (gapSum _ _ _))
  rw [scale]
  conv => rhs; rw [← (tuples 2816 9).size]
  apply boundSum
  intro x
  have h := Wide.simulation (fun _ => secrets x) (fun _ => (r.challenge g))
    (fun a => r.test g a (sampleRelation a x)) q n
    (fun a => r.budget g a _)
  unfold decision
  simp only [fullSample]
  exact h

def trials (n : Nat) (gs : List G) := gs.length * (9^2816 * Wide.population n)
def advantage (gs : List G) :=
  gap (total gs r.structured * 8380417^1536) (total gs r.uniform * 9^2816)

private theorem combine {h l u w r k c N U : Nat} (unif : u ≤ U)
    (sim : gap h l * k ≤ N*c) :
    h*r*k ≤ (gap (l*r) (u*w) + U*w)*k + N*r*c := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Recovery.transfer (L := l) (W := w) unif))
  rw [Nat.add_assoc,Nat.add_mul,Nat.add_comm, Nat.mul_right_comm (gap h l)]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_right _ sim)
    (Nat.le_of_eq (Nat.mul_right_comm _ _ _))) _

/-- All counts share the same base population after multiplying the
    structured counts by the relation count and the uniform counts by
    the short-pair count. U bounds wins on uniform inputs. -/
theorem transfer (gs : List G) {U : Nat} (bound : total gs r.uniform ≤ U) :
    total gs r.realCount * 8380417^1536 * 2^2301 ≤
      (r.advantage gs + U * 9^2816) * 2^2301 +
      trials (n := n) gs * 8380417^1536 * charge q n := by
  unfold advantage
  apply combine bound
  apply Nat.le_trans (Nat.mul_le_mul_right _ (gapSum _ _ _))
  rw [scale]
  apply Nat.le_trans (boundSum gs _ _ r.perGame)
  unfold trials
  rw [Nat.mul_assoc gs.length, Nat.mul_assoc (9^2816)]
  exact Nat.le_refl _

#print axioms transfer
end Model
end
end LatticePost.Wide
