import QuantumPartition

/-! Sample one compatible column for the entire key-only run.
    The distributional equality is used only in the uniform game. -/
namespace LatticePost.QuantumForgery
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n k : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

variable {q nTrials : Nat} (g : Case b R q nTrials)

def reader (a : Matrix) (p : Ordinary.Public) (v : Ordinary.Coins) : Client b R Submission :=
  client a (Ordinary.liftKey p v) g.expand (g.digest a p) (forward a p g.expand (g.digest a p))
    (g.strategy a p) [] []

theorem readerBound (a : Matrix) (p : Ordinary.Public) (v : Ordinary.Coins) :
    Limited q nTrials (reader g a p v) :=
  clientBound _ _ _ _ _ _ (g.budget a p) _ _

def keyOnly (a : Matrix) (p : Ordinary.Public) : R :=
  avg Ordinary.coins.xs fun v => avg tables.xs fun h =>
    eval (ordinary a p g.expand (g.digest a p)) h (reader g a p v) (g.start a p)

def rounded (a : Matrix) (t : Relation) : R := keyOnly g a (Ordinary.compress t)

def fullScore (a : Matrix) (t : Relation) : R :=
  let p := Ordinary.compress t
  let d := g.digest a p
  avg tables.xs fun h =>
    eval some h (client a t g.expand d (localCheck a g.expand d p) (g.strategy a p) [] [])
      (g.start a p)

def pairScore (a : Matrix) (t : Relation) : R :=
  let p := Ordinary.compress t
  let d := g.digest a p
  avg tables.xs fun h =>
    eval (collision d) h (client a t g.expand d (witness a p g.expand d)
      (g.strategy a p) [] []) (g.start a p)

def passScore (a : Matrix) (t : Relation) : R :=
  let p := Ordinary.compress t
  let d := g.digest a p
  avg tables.xs fun h =>
    eval (ordinary a p g.expand d) h (client a t g.expand d (forward a p g.expand d)
      (g.strategy a p) [] []) (g.start a p)

theorem fullSplit (a : Matrix) (t : Relation) :
    fullScore g a t = passScore g a t + pairScore g a t := by
  unfold fullScore passScore pairScore
  rw [← avgAdd]
  apply congrArg (avg tables.xs)
  funext h
  exact splitScore _ _ _ _ _ rfl _ [] [] h (fun _ _ => rfl) _

theorem keyLift (a : Matrix) (p : Ordinary.Public) :
    keyOnly g a p = avg Ordinary.coins.xs fun v => passScore g a (Ordinary.liftKey p v) := by
  apply congrArg (avg Ordinary.coins.xs)
  funext v
  rw [passScore,Ordinary.roundTrip]
  rfl

theorem coinCount : 0 < Ordinary.coins.xs.length := by
  rw [Ordinary.coins.size]
  exact Nat.pow_pos (by decide)

theorem columnCount : 0 < Ordinary.columns.xs.length := by
  rw [Ordinary.columns.size]
  exact Nat.pow_pos (by decide)

theorem secretCount : 0 < (tuples 2816 9).xs.length := by
  rw [(tuples 2816 9).size]
  exact Nat.pow_pos (by decide)

theorem weightedLift (test : Relation → R) :
    (avg Ordinary.columns.xs fun t => avg Ordinary.coins.xs fun v =>
      test (Ordinary.liftKey (Ordinary.compress t) v)) = avg Ordinary.columns.xs test := by
  obtain ⟨w,twice,lift⟩ := Ordinary.rankCoupling
  have h := rearrange Ordinary.columns Ordinary.coins (fun y => test y.1) w w twice twice
  simp only [lift,avgConst _ coinCount] at h
  exact h

abbrev Test (R : Type) := Matrix → Relation → R

def structured (test : Test R) : R :=
  avg (tuples 2816 9).xs fun x => avg setups.xs fun a => test a (Recovery.sampleRelation a x)

def uniform (test : Test R) : R :=
  avg setups.xs fun a => avg Ordinary.columns.xs (test a)

theorem uniformSplit :
    uniform (fullScore g) = uniform (rounded g) + uniform (pairScore g) := by
  unfold uniform
  rw [← avgAdd]
  apply congrArg (avg setups.xs)
  funext a
  have transfer : avg Ordinary.columns.xs (rounded g a) =
      avg Ordinary.columns.xs (passScore g a) := by
    unfold rounded
    simp only [keyLift]
    exact weightedLift _
  rw [transfer,← avgAdd]
  exact congrArg (avg Ordinary.columns.xs) (funext (fullSplit g a))

#print axioms readerBound
#print axioms fullSplit
#print axioms keyLift
#print axioms weightedLift
#print axioms uniformSplit
end
end LatticePost.QuantumForgery
