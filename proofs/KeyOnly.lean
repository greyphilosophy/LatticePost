import PairTransfer

/-! The outside challenger supplies the matrix, rounded column and an
    immutable challenge oracle. Neither the low part nor a signing oracle
    is an input to the public reader or to its verification test. -/
namespace LatticePost.Ordinary
open Classical PointMass ClassicalGame Transform Bounds Forgery
noncomputable section
set_option exponentiation.threshold 42000

open ClassicalStep

variable {q s : Nat}

/-- Fix the independent auxiliary functions and adversary coins.
    Choose digest to be the public framed message representative.
    Both the digest and strategy factor through the rounded key. -/
structure Case (q s : Nat) where
  challenge : Expand
  digest : Matrix → Public → DigestFn
  strategy : Matrix → Public → Search
  budget : ∀ a p, Budget (strategy a p) q s

def model (g : Case q s) : Game q s where
  challenge := g.challenge
  digest a t := g.digest a (compress t)
  strategy a t := g.strategy a (compress t)
  budget a t := g.budget a (compress t)

def withColumn (g : Case q s) (a : Matrix) (t : Relation) (cs : Fork.Coins) : Reader :=
  readOnly (simulate a (Recovery.full t) g.challenge)
    (compile (g.digest a (compress t)) [] (g.strategy a (compress t))) cs id

def reader (g : Case q s) (a : Matrix) (p : Public) (v : Coins) (cs : Fork.Coins) : Reader :=
  withColumn g a (liftKey p v) cs

/-- No extra oracle read by the strategy. The verifier uses one more. -/
theorem readerBound (g : Case q s) (a : Matrix) (p : Public) (v : Coins) (cs : Fork.Coins)
    (base : Oracle) : (Fork.reads base (reader g a p v cs)).length ≤ q := by
  let t := liftKey p v
  let k := compress t
  have fit := fitCompile (fun _ => false) (g.digest a k) [] (g.strategy a k)
    q s (512*s) (g.budget a k) (Nat.le_refl _)
  exact readCap (simulate a (Recovery.full t) g.challenge) _ _ cs id _ _ fit base

/-- The ordinary verifier is applied to the explicit message and signature.
    The outer sum over the lift coins is part of the decision test. -/
def test (g : Case q s) (a : Matrix) (p : Public) : Nat :=
  total coins.xs fun v => total tables.xs fun base => total (Fork.tapesFor s) fun cs =>
    bit (verify a p g.challenge (g.digest a p) base
      (Fork.run base (reader g a p v cs)) = true)

def fullScore (g : Case q s) (a : Matrix) (t : Relation) :=
  total tables.xs fun base => total (Fork.tapesFor s) fun cs =>
    bit (verify a (compress t) g.challenge (g.digest a (compress t)) base
      (Fork.run base (withColumn g a t cs)) = true)

theorem relift (g : Case q s) (a : Matrix) (p : Public) :
    test g a p = total coins.xs (fun v => fullScore g a (liftKey p v)) := by
  unfold test fullScore reader
  apply Fork.eqSum
  intro v
  rw [roundTrip]

theorem givenEq (g : Case q s) (a : Matrix) (b : Relation) :
    fullScore g a (neg b) = experiment (model g) a (neg b) (.target b) := by
  unfold fullScore experiment
  apply Fork.eqSum
  intro base
  let d := g.digest a (compress (neg b))
  let z := g.strategy a (compress (neg b))
  let check := verify a (compress (neg b)) g.challenge d base
  have fit := fitCompile check d [] z q s _ (g.budget _ _) (Nat.le_refl _)
  have h := readScore _ (Fork.independentSim a b g.challenge) check
    (compile d [] z) base id (fun _ _ _ e => e) _ _ fit
  exact h.symm.trans (pairScore a b g.challenge d [] z base base (initial _ _) _)

def uniform (g : Case q s) :=
  total setups.xs fun a => total columns.xs fun t => test g a (compress t)

def keyOnly (g : Case q s) :=
  total (tuples 2816 9).xs fun x =>
    total setups.xs fun a => test g a (compress (Recovery.sampleRelation a x))

/-- With a uniform input to the second MLWE test, the key-only score
    is exactly the old noncollision term after padding by lift coins. -/
theorem uniformEq (g : Case q s) :
    uniform g = targetCount (model g) * lifts := by
  unfold uniform targetCount blocks
  rw [prodSum,scale]
  apply Fork.eqSum
  intro a
  simp only [relift]
  rw [uniformLift]
  apply congrArg (fun n => n*lifts)
  have perm := reindex columns neg neg negNeg negNeg (fullScore g a)
  rw [← perm]
  exact Fork.eqSum _ (givenEq g a)

#print axioms readerBound
#print axioms relift
#print axioms givenEq
#print axioms uniformEq

end
end LatticePost.Ordinary
