import ResourceBudget

/-! A key-only comparison on structured keys without a switch to uniform.
    Only the challenger to the resulting reader discloses the unrounded
    public relation. The verifier, digest and outer strategy use the usual
    compressed public column. -/
namespace LatticePost.FullColumn
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

/-- Independent backgrounds are mathematical parameters. Any resource
    instantiation must charge for access to their tables. No signing
    interface is present. The start and tree cannot depend on the sampled
    base challenge oracle or the short witness. -/
structure Player (b : Space I n) (R X : Type) (O : Type := Submission) [Field R] [LinearOrder R] [OrderedRing R] where
  start : X × Pads × Context → Matrix → Relation → I → R
  norm : ∀ z a col, energy (coords b) (start z a col) = 1
  tree : X × Pads × Context → Matrix → Relation → Client b R O

variable (coins : Space X m) (aux : X → Aux)

def score (p : Player b R X) : R :=
  avg (backgrounds coins).xs fun z => structured fun a col =>
    let pub := Ordinary.compress col
    avg tables.xs fun h =>
      eval (ordinary a pub (expansion (aux z.1)) (digest (aux z.1) z.2.2.1 pub))
        h (p.tree z a col) (p.start z a col)

variable (g : Wire.Strategy b R r t)

def compile : Player b R X where
  start z a col := (environment aux (Wire.compileWire g) z).start a (Ordinary.compress col)
  norm z a col := (environment aux (Wire.compileWire g) z).norm a (Ordinary.compress col)
  tree z a col :=
    let game := environment aux (Wire.compileWire g) z
    let pub := Ordinary.compress col
    let d := game.digest a pub
    client a col game.expand d (QuantumForgery.forward a pub game.expand d) (game.strategy a pub) [] []

theorem limited (z : X × Pads × Context) (a : Matrix) (col : Relation) :
    Limited (3*r+1) t ((compile aux g).tree z a col) :=
  clientBound _ _ _ _ _ _ ((environment aux (Wire.compileWire g) z).budget a
    (Ordinary.compress col)) _ _

theorem scored : score coins aux (compile aux g) =
    avg (backgrounds coins).xs fun z =>
      structured (passScore (environment aux (Wire.compileWire g) z)) := by
  unfold score
  apply congrArg (avg (backgrounds coins).xs)
  funext z
  apply congrArg structured
  funext a col
  simp only [passScore,compile,environment,wrap,build]

/-- The collision experiment has a structured column as well. -/
def collisions := avg (backgrounds coins).xs fun z =>
  structured (collisionScore (environment aux (Wire.compileWire g) z))

theorem sameDistribution {q : Nat} (game : Case b R q t) (hq : q ≤ 2^125)
    (ht : t ≤ 2^104) :
    lp game ≤ structured (passScore game) + structured (collisionScore game) +
      QuantumTarget.eps R 918 := by
  apply Preorder.le_trans (replacement game hq ht)
  refine OrderedAdd.add_le_add ?_ (Preorder.le_refl _)
  unfold structured
  rw [← avgAdd]
  apply avgLe
  intro x
  rw [← avgAdd]
  apply avgLe
  intro a
  rw [fullSplit]
  exact OrderedAdd.add_le_add (Preorder.le_refl _) (avgLe _ fun _ => pairLe _ _ _ _ _ _ _ _ _ _)

theorem raw (pos : 0 < coins.xs.length) (hq : 3*r+1 ≤ 2^125) (ht : t ≤ 2^104) :
    QuantumTarget.wireSuccess coins aux g ≤ score coins aux (compile aux g) +
      collisions coins aux g + (QuantumTarget.eps R 918 + setupLoss R (2*r)) := by
  let p := Wire.compileWire g
  have change := avgLe coins.xs fun x => avgLe pads.xs fun z => Seeded.transfer (build (aux x) z p)
  simp only [avgAdd,avgConst _ posPads,avgConst _ pos] at change
  have cmp := avgLe (backgrounds coins).xs fun z =>
    sameDistribution (environment aux p z) hq ht
  have nz : 0 < (backgrounds coins).xs.length := prodPos _ _ pos (prodPos _ _ posPads posContext)
  rw [avgAdd,avgConst _ nz,avgAdd] at cmp
  have step := OrderedAdd.add_le_add cmp (Preorder.le_refl (setupLoss R (2*r)))
  unfold backgrounds at step
  simp only [productMean,environment] at step
  have h := Preorder.le_trans change step
  rw [Semiring.add_assoc _ _ (setupLoss R (2*r))] at h
  have first := avgLe coins.xs fun x => finiteLe (aux x) p
  simp only [rawEq] at first
  rw [scored]
  simp only [QuantumTarget.wireSuccess,Wire.successEq,collisions,backgrounds,productMean,environment]
  exact Preorder.le_trans first h

#print axioms limited
#print axioms scored
#print axioms sameDistribution
#print axioms raw
end
end LatticePost.FullColumn
