import WideReduction

/-!
The classical recovery experiment for mixed widths and any hard global
attempt budget. The candidate is tested against the full MLWE relation.
Only this public test sees the final guess. Every rejection is visible.
-/
namespace LatticePost.Wide.RecoveryGame
open PointMass ClassicalGame Bounds Recovery
noncomputable section
set_option exponentiation.threshold 30000

inductive Search where
  | finish (guess : Option Candidate)
  | query (x : Input) (next : Seeds → Search)
  | attempt (msg : Msg) (next : Option Signature → Search)

def judge (a : Matrix) (t : Relation) : Search → Wide.Test
  | .finish v => .stop (accepts a t v)
  | .query x k => .ask x (fun v => judge a t (k v))
  | .attempt m k => .sign m (fun v => judge a t (k v))

structure Game (q n : Nat) where
  challenge : Expand
  strategy : Matrix → Relation → Search
  budget : ∀ a t, Fits (judge a t (strategy a t)) q n

variable {q n : Nat}

def model (q n : Nat) : Model (Game q n) q n where
  challenge := Game.challenge
  test g a t := judge a t (g.strategy a t)
  budget g := g.budget

private theorem noWitness (a : Matrix) (t : Relation) (abs : hasWitness (sampleRelation a) t = 0)
    (ds : List Bundle) (vs : List Seeds) (s : Action) (p : Search) (k : Nat) (h : Oracle) :
    score ds vs s (judge a t p) k h = 0 := by
  induction p generalizing k h with
  | finish v => simp only [judge,absent a t abs v, score, Bool.false_eq_true, if_false]
  | query x f ih => rw [judge,score]; exact ih _ _ _
  | attempt m f ih =>
    rw [judge,score]
    simp only [ih,constant,Nat.mul_zero]

theorem uniformBound (g : Game q n) :
    (model q n).uniform g ≤ 9^2816 * Wide.population n := by
  have bound (a : Matrix) (t : Relation) :
      (model q n).decision g a t ≤ hasWitness (sampleRelation a) t * (tableCount * rolls n) := by
    unfold Model.decision
    simp only [model]
    by_cases h : hasWitness (sampleRelation a) t = 0
    · have zero := funext (noWitness a t h bundles.xs seeds.xs
        (Wide.simulated a (full t) g.challenge) (g.strategy a t) n)
      rw [zero,constant,Nat.mul_zero]
      exact Nat.zero_le _
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h))
    apply Nat.le_trans (boundSum tables.xs _ (rolls n) (fun o =>
      scoreLe _ _ _ _ _ _ (g.budget a t) o))
    exact Nat.le_of_eq (congrArg (· * rolls n) tables.size)
  unfold Model.uniform Wide.population
  rw [Nat.mul_left_comm (9^2816) setups.xs.length]
  apply boundSum
  intro a
  apply Nat.le_trans (monotone _ (bound a))
  rw [← scale]
  exact Nat.mul_le_mul_right _ (witnessCount _)

/-- Divide by trials times 8380417^1536 times 2^2301 for a nonempty list
    of independent tapes. The advantage is that of the specific MLWE test. -/
theorem keyRecovery (gs : List (Game q n)) :
    total gs (model q n).realCount * 8380417^1536 * 2^2301 ≤
      ((model q n).advantage gs + Model.trials n gs * 9^2816) * 2^2301 +
      Model.trials n gs * 8380417^1536 * charge q n := by
  exact (model q n).transfer gs (boundSum _ _ _ uniformBound)

#print axioms uniformBound
#print axioms keyRecovery

end
end LatticePost.Wide.RecoveryGame
