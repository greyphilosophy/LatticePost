import Conditional128

/-! The alternative pair of games use the same resource ceiling. The
    games below quantify over independent players without referencing
    LatticePost signing, verification or recovery in their scoring rules. -/
namespace LatticePost.DirectWork
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open QuantumTarget FullColumn

variable (coins : Space X m) (aux : X → Aux)

def distinguish (p : Player b R X Check) : R :=
  advantage fun a col => avg (backgrounds coins).xs fun z => avg tables.xs fun h =>
    eval some h (p.tree z a col) (p.start z a col)

def succeed (p : Player b R X (Option Offer)) : R :=
  avg (backgrounds coins).xs fun z => uniform fun a col => avg tables.xs fun h =>
    eval (judge a col (expansion (aux z.1))) h (p.tree z a col) (p.start z a col)

variable (g : Wire.Strategy b R r t)

def decision : Player b R X Check where
  start z a col := (environment aux (Wire.compileWire g) z).start a (Ordinary.compress col)
  norm z a col := (environment aux (Wire.compileWire g) z).norm a (Ordinary.compress col)
  tree z a col := decisionClient (environment aux (Wire.compileWire g) z) a col

def target : Player b R X (Option Offer) where
  start z a col := (environment aux (Wire.compileWire g) z).start a
    (Ordinary.compress (Forgery.neg col))
  norm z a col := (environment aux (Wire.compileWire g) z).norm a
    (Ordinary.compress (Forgery.neg col))
  tree z a col := QuantumTarget.reader (environment aux (Wire.compileWire g) z) a col

theorem scores :
    distinguish coins (decision aux g) = decisionGap coins aux g ∧
    succeed coins aux (target aux g) = targetScore coins aux g := by
  constructor
  · apply congrArg advantage
    funext a col
    simp only [decision,QuantumTarget.test,decisionClient,fullScore]
  · apply congrArg (avg (backgrounds coins).xs)
    funext z
    apply congrArg uniform
    funext a col
    simp only [target,QuantumTarget.score,environment,wrap,build]

def cost (j : Job) (w r t : Nat) := work exampleRates .trie j w r t

theorem decisionCost (w : Nat) :
    cost .decision w r t = original w r t + (2^26 + 2^26) + r*3976 + t*(2^20+1024) := by
  unfold cost original work Resources.allowance prices lookupCost exampleRates trieLogic trieReads seedBits
  simp only [if_true]
  omega

theorem bothCosts (w : Nat) (budget : original w r t ≤ 2^128) :
    cost .decision w r t ≤ ceiling ∧ cost .target w r t ≤ ceiling ∧
    storedBits .trie .decision t < 2^127 ∧ storedBits .trie .target t < 2^127 := by
  obtain ⟨hr,ht,hc,hm⟩ := room w budget
  refine ⟨?_,hc,?_,hm⟩
  · rw [decisionCost]
    unfold ceiling original
    unfold original at budget
    omega
  · unfold storedBits records
    simp only [if_true]
    omega

theorem paths (z : X × Pads × Context) (a : Matrix) (col : Relation) :
    let d := prices exampleRates .trie .decision t
    let p := prices exampleRates .trie .target t
    Funded d t (Resources.allowance d r t) ((decision aux g).tree z a col) ∧
    Funded p t (Resources.allowance p r t) ((target aux g).tree z a col) :=
  ⟨(bothClients _ aux g z a col).1,(bothClients _ aux g z a col).2⟩

#print axioms scores
#print axioms decisionCost
#print axioms bothCosts
#print axioms paths
end
end LatticePost.DirectWork
