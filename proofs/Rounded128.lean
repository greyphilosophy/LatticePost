import RoundedWork

/-! The low column disappears from the ordinary key-only premise.
    The separate comparison test takes a full Module-LWE challenge. -/
namespace LatticePost.RoundedBridge
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open FullColumn

open QuantumTarget
variable (coins : Space X m) (aux : X → Aux) (g : Wire.Strategy b R r t)
variable {w : Nat}

theorem exactDifference (pos : 0 < coins.xs.length) :
    let p := FullColumn.compile aux g
    let delta := FullColumn.score coins aux p - ordinaryScore coins aux (publicReader aux g)
    2 * gap coins aux p = if 0 ≤ delta then delta else -delta := by
  dsimp only
  rw [ordinaryEq,same]
  exact exactGap _ _ _ pos

theorem noSigns (g₀ : Wire.Strategy b R r 0) :
    FullColumn.score coins aux (FullColumn.compile aux g₀) =
      ordinaryScore coins aux (publicReader aux g₀) := by
  rw [ordinaryEq,same,FullColumn.scored]
  apply congrArg (avg (backgrounds coins).xs)
  funext z
  apply congrArg structured
  funext a col
  let game := environment aux (Wire.compileWire g₀) z
  let pub := Ordinary.compress col
  let d := game.digest a pub
  let act := Wide.simulated a (Recovery.full col) game.expand
  have atLift (v : Ordinary.Coins) :
      atFull aux (FullColumn.compile aux g₀) z a (Ordinary.liftKey pub v) =
        passScore game a col := by
    apply congrArg (avg tables.xs)
    funext h
    have eq (t : Relation) := QuantumForgery.direct a pub game.expand d act t
      (game.strategy a pub) (game.budget a pub) h (game.start a pub)
    have step := (eq (Ordinary.liftKey pub v)).symm.trans (eq col)
    simp only [FullColumn.compile,Ordinary.roundTrip,check]
    simp only [game,pub,d,environment,wrap,build] at step ⊢
    exact step
  unfold publicReader
  rw [resample]
  exact (show (avg Ordinary.coins.xs fun v =>
    atFull aux (FullColumn.compile aux g₀) z a (Ordinary.liftKey pub v)) = passScore game a col
    from by simp only [atLift,avgConst _ coinCount]).symm

theorem raw (pos : 0 < coins.xs.length) (hq : 3*r+1 ≤ 2^125) (ht : t ≤ 2^104) :
    wireSuccess coins aux g ≤ ordinaryScore coins aux (publicReader aux g) +
      2 * gap coins aux (FullColumn.compile aux g) + FullColumn.collisions coins aux g +
      (eps R 918 + setupLoss R (2*r)) := by
  rw [ordinaryEq]
  exact Preorder.le_trans (FullColumn.raw coins aux g pos hq ht)
    (OrderedAdd.add_le_add (OrderedAdd.add_le_add (standardBound _ _ _ pos)
      (Preorder.le_refl _)) (Preorder.le_refl _))

theorem witness128 (pos : 0 < coins.xs.length) (budget : original w r t ≤ 2^128)
    (ideal : DigestEstimate coins aux g) :
    charge w r t ≤ ceiling ∧
    wireSuccess coins aux g ≤ ordinaryScore coins aux (publicReader aux g) +
      2 * gap coins aux (FullColumn.compile aux g) + eps R 39 := by
  refine ⟨fitsBudget budget,?_⟩
  rw [ordinaryEq]
  exact Preorder.le_trans (FullColumn.witness128 coins aux g pos budget ideal).2
    (OrderedAdd.add_le_add (standardBound _ _ _ pos) (Preorder.le_refl _))

/- These predicates must enforce a concrete access and machine model.
   The ordinary reader and the one-branch decision test are separate
   computations, each charged for all local work. -/
variable (paidO : Reader b R X → Nat → Prop)
variable (paidD : Player b R X → Nat → Prop)

def OrdinarySecure (limit : Nat) : Prop :=
  ∀ p u, u ≤ limit → paidO p u → 16 * ordinaryScore coins aux p ≤ 1

def ComparisonSecure (limit : Nat) : Prop :=
  ∀ p u, u ≤ limit → paidD p u → 16 * gap coins aux p ≤ 3

theorem work128 (pos : 0 < coins.xs.length) (budget : original w r t ≤ 2^128)
    (ideal : DigestEstimate coins aux g)
    (runO : paidO (publicReader aux g) (charge w r t))
    (runD : paidD (FullColumn.compile aux g) (charge w r t))
    (ordinaryOK : OrdinarySecure coins aux paidO ceiling)
    (decisionOK : ComparisonSecure coins aux paidD ceiling) :
    2 * wireSuccess coins aux g < 1 := by
  obtain ⟨room',cmp⟩ := witness128 coins aux g pos budget ideal
  have ho := ordinaryOK _ _ room' runO
  have hd := decisionOK _ _ room' runD
  exact belowHalf (by decide +kernel) cmp (by grind)

#print axioms exactDifference
#print axioms noSigns
#print axioms raw
#print axioms witness128
#print axioms work128
end
end LatticePost.RoundedBridge
