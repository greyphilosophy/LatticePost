import FullColumnLoss

/-! Resource budgets for the ordinary full-column reader. The target
    terminal price already covers digest filtering and the ordinary check.
    No synthetic column is sampled and no lattice offer is required. -/
namespace LatticePost.FullColumn
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

def original (w r t : Nat) := w + r*2^22 + t*2^26

def ceiling := 2^128 + 2^122 + 2^108

def charged (w r t : Nat) := work exampleRates .trie .target w r t

theorem expandWork (w r t : Nat) :
    charged w r t = original w r t + (2^26 + 2^27) + r*3976 + t*(2^20+32) := by
  unfold charged original work Resources.allowance prices lookupCost exampleRates trieLogic trieReads seedBits
  simp only [if_true]
  omega

theorem room (w : Nat) (cost : original w r t ≤ 2^128) :
    r ≤ 2^106 ∧ t ≤ 2^102 ∧ charged w r t ≤ ceiling ∧
    storedBits .trie .target t < 2^127 := by
  rw [expandWork]
  unfold original at cost ⊢
  unfold ceiling storedBits records
  simp only [reduceCtorEq,if_false]
  omega

theorem near : 10000*ceiling < 10157*2^128 := by decide +kernel

theorem loose (w : Nat) (hw : w ≤ 2^128) (hr : r ≤ 2^123) (ht : t ≤ 2^104) :
    charged w r t < 2^146 := by rw [expandWork]; unfold original; omega

variable (aux : X → Aux) (g : Wire.Strategy b R r t)

def Scheduled (w cap : Nat) (p : Player b R X) (reads trials : Nat) : Prop :=
  ∀ z a col,
    let rates := prices exampleRates .trie .target trials
    w + exampleRates.startup + allowance rates reads trials ≤ cap ∧
    Funded rates trials (allowance rates reads trials) (p.tree z a col) ∧
    Limited (3*reads+1) trials (p.tree z a col)

theorem scheduled {w cap : Nat} (budget : charged w r t ≤ cap) :
    Scheduled w cap (compile aux g) r t := by
  intro z a col
  refine ⟨budget,?_,limited aux g z a col⟩
  let mat := ClassicalStep.put z.2.2.2.1 z.2.2.1 a
  exact perPath _ t a col _ _ _ (aux z.1) z.2.1 mat z.2.2.2.2 _ [] []
    (g.cap (Wire.publicBytes z.2.2.1 (Ordinary.compress col))) (by simp) (by simp)

#print axioms expandWork
#print axioms room
#print axioms near
#print axioms loose
#print axioms scheduled
end
end LatticePost.FullColumn
