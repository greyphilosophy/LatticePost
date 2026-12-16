import Witness

/-!
A single classical test of an expanded MLWE instance. The two input
distributions use the same code, coins, oracle and signing interface.
-/
namespace LatticePost.Recovery
open ClassicalGame PointMass Transform Bounds
noncomputable section
set_option exponentiation.threshold 30000

/-- The strategy can return a candidate or give up. It cannot set the
    acceptance bit. All queries can depend on previous replies. -/
inductive Search where
  | finish (guess : Option Candidate)
  | query (x : Input) (next : Seeds → Search)
  | request (msg : Request) (next : Nat → Option Signature → Search)

def judge (a : Matrix) (t : Relation) : Search → Client
  | .finish v => .stop (accepts a t v)
  | .query x k => .query x fun v => judge a t (k v)
  | .request msg k => .request msg fun i v => judge a t (k i v)

/-- Fix all independent auxiliary functions and strategy coins before
    sampling the input. Even the full t may be shown to the strategy. -/
structure Game (qH qS : Nat) where
  challenge : Expand
  strategy : Matrix → Relation → Search
  budget : ∀ a t, Within (judge a t (strategy a t)) qH qS

variable {qH qS : Nat}

def play (g : Game qH qS) (a : Matrix) (t : Relation) :=
  expand 512 (judge a t (g.strategy a t))

/-- Number of accepting oracle tables and simulator tapes on input (a,t).
    Neither the strategy nor the simulator takes a short key as an input. -/
def decision (g : Game qH qS) (a : Matrix) (t : Relation) : Nat :=
  total tables.xs (score draws.xs seeds.xs (simulate a (full t) g.challenge)
    (play g a t) (512*qS))

def world (g : Game qH qS) (x : Witness) : Environment where
  sk _ := secrets x
  challenge _ := g.challenge
  client a := judge a (sampleRelation a x) (g.strategy a (sampleRelation a x))

private theorem extra (p : Client) (q s : Nat) (h : Within p q s) : Within p (q+1) s := by
  induction p generalizing q s with
  | stop => exact True.intro
  | query x k ih =>
    rw [Within] at h ⊢
    refine ⟨by omega,fun v => ?_⟩
    rw [show q+1-1 = q-1+1 by omega]
    exact ih v _ _ (h.2 v)
  | request msg k ih =>
    rw [Within] at h ⊢
    exact ⟨h.1,fun i v => ih i v _ _ (h.2 i v)⟩

theorem worldBudget (g : Game qH qS) (x : Witness) (a : Matrix) :
    Within ((world g x).client a) (qH+1) qS :=
  extra _ _ _ (g.budget a _)

/-- For structured inputs the public decision experiment is exactly
    the simulated side of the signing theorem, for every fixed short pair. -/
theorem structuredEq (g : Game qH qS) (x : Witness) :
    simWins qS (world g x) =
      total setups.xs (fun a => decision g a (sampleRelation a x)) := by
  unfold simWins simulated wins
  apply congrArg (total setups.xs)
  funext a
  unfold decision
  rw [fullSample]
  rfl

private def Loses : Test → Prop
  | .stop b => b = false
  | .ask _ k => ∀ v, Loses (k v)
  | .sign _ k => ∀ o, Loses (k o)

private theorem retriesLose (msg : Request) (k : Nat → Option Signature → Test)
    (left used : Nat) (lose : ∀ i v, Loses (k i v)) :
    Loses (retriesFor msg k left used) := by
  induction left generalizing used with
  | zero => exact lose _ _
  | succ n ih =>
    rw [retriesFor,Loses]
    intro v
    cases v with
    | none => exact ih _
    | some => exact lose _ _

private theorem judgeLoses (a : Matrix) (t : Relation) (h : hasWitness (sampleRelation a) t = 0)
    (p : Search) : Loses (expand 512 (judge a t p)) := by
  induction p with
  | finish v => rw [judge,expand,Loses]; exact absent a t h v
  | query x k ih => rw [judge,expand,Loses]; exact ih
  | request msg k ih =>
    rw [judge,expand]
    exact retriesLose _ _ _ _ ih

private theorem scoreZero (ds : List Draws) (vs : List Seeds) (s : Step Input Seeds Draws Request Signature) (p : Test)
    (n : Nat) (h : Oracle) (lose : Loses p) : score ds vs s p n h = 0 := by
  induction p generalizing n h with
  | stop b =>
    rw [Loses] at lose
    rw [score,lose]
    rfl
  | ask x k ih =>
    rw [Loses] at lose
    rw [score]
    exact ih _ _ _ (lose (h x))
  | sign msg k ih =>
    rw [Loses] at lose
    rw [score]
    have e := fun o n h => ih o n h (lose o)
    simp only [e,constant,Nat.mul_zero]

theorem decisionZero (g : Game qH qS) (a : Matrix) (t : Relation)
    (h : hasWitness (sampleRelation a) t = 0) : decision g a t = 0 := by
  have e : ∀ o, score draws.xs seeds.xs (simulate a (full t) g.challenge)
      (play g a t) (512*qS) o = 0 := fun o => scoreZero _ _ _ _ _ o (judgeLoses a t h _)
  unfold decision
  rw [funext e,constant,Nat.mul_zero]

theorem decisionLe (g : Game qH qS) (a : Matrix) (t : Relation) :
    decision g a t ≤ hasWitness (sampleRelation a) t * (tableCount * tapes (512*qS)) := by
  by_cases h : hasWitness (sampleRelation a) t = 0
  · rw [decisionZero g a t h]
    exact Nat.zero_le _
  have fit := fitsExpand 512 _ _ _ (g.budget a t)
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h))
  unfold decision
  apply Nat.le_trans (boundSum tables.xs _ (tapes (512*qS)) (fun o =>
    scoreLe _ _ _ _ _ _ fit o))
  exact Nat.le_of_eq (congrArg (· * tapes (512*qS)) tables.size)

/-- Successful decisions over (A,As₁+s₂) and over independent (A,t).
    The short pairs are sampled with multiplicity even if images coincide. -/
def structuredCount (g : Game qH qS) : Nat :=
  total (tuples 2816 9).xs fun x =>
    total setups.xs fun a => decision g a (sampleRelation a x)

def uniformCount (g : Game qH qS) : Nat :=
  total setups.xs fun a => total (tuples 1536 8380417).xs (decision g a)

theorem uniformBound (g : Game qH qS) :
    uniformCount g ≤ 9^2816 * population (512*qS) := by
  have fixed (a : Matrix) :
      total (tuples 1536 8380417).xs (decision g a) ≤
        9^2816 * (tableCount * tapes (512*qS)) := by
    apply Nat.le_trans (monotone _ (decisionLe g a))
    rw [← scale]
    exact Nat.mul_le_mul_right _ (witnessCount _)
  unfold uniformCount population
  rw [Nat.mul_left_comm (9^2816) setups.xs.length]
  exact boundSum _ _ _ fixed

#print axioms structuredEq
#print axioms decisionZero
#print axioms uniformBound

end
end LatticePost.Recovery
