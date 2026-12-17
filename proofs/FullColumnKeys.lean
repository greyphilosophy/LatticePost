import FullColumnGame

/-! Identify precisely the additional input of the structured reader.
    The genuine low component is supplied, never inferred from a key. -/
namespace LatticePost.FullColumn
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

def lowDigits (col : Relation) := t0 (Recovery.full col)

def combine (pub : Ordinary.Public) (low : Full) : Relation :=
  Recovery.flattenRelation fun r i => 8192 * ((pub (output r i)).val : Int) + low r i

theorem splitKey (col : Relation) (r : Row) (i : Index) :
    -4095 ≤ lowDigits col r i ∧ lowDigits col r i ≤ 4096 ∧
    8192 * (((Ordinary.compress col) (output r i)).val : Int) + lowDigits col r i =
      Recovery.full col r i := by
  unfold lowDigits t0 Recovery.full Ordinary.compress Ordinary.bucket
  simp only
  omega

theorem keyEq (col : Relation) :
    combine (Ordinary.compress col) (lowDigits col) = col := by
  unfold combine
  have h : (fun r i => 8192 * (((Ordinary.compress col) (output r i)).val : Int) +
      lowDigits col r i) = Recovery.full col := by
    funext r i
    exact (splitKey col r i).2.2
  rw [h,Recovery.flatFull]

/-- Supplying exactly the high and low components changes neither the
    initial state nor any node of the reader. -/
theorem sameReader (p : Player b R X) (z : X × Pads × Context) (a : Matrix) (col : Relation) :
    let supplied := combine (Ordinary.compress col) (lowDigits col)
    p.start z a supplied = p.start z a col ∧ p.tree z a supplied = p.tree z a col := by
  simp only [keyEq,and_self]

#print axioms splitKey
#print axioms keyEq
#print axioms sameReader
end
end LatticePost.FullColumn
