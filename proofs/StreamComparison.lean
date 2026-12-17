import StreamBuffers

/-! A single decision test samples the common auxiliary data in both worlds. -/
namespace LatticePost.Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

variable (coins : Space X m) (aux : X → Aux) {q t k : Nat} (g : Plan b R q t k)

def backgrounds := product coins (product pads contexts)

def environment (z : X × Pads × Context) := wrap (build (aux z.1) z.2.1 g) z.2.2

def keyOnlyScore := avg coins.xs fun x =>
  avg pads.xs fun z => ordinarySuccess (build (aux x) z g)

def singleDecision := advantage (mixture (backgrounds coins).xs (environment aux g))

def digestPairs := avg coins.xs fun x =>
  avg pads.xs fun z => pairSuccess (build (aux x) z g)

theorem commonBound (pos : 0 < coins.xs.length)
    (hq : q ≤ 2^125) (ht : t ≤ 2^104) (hk : k ≤ 2^60) :
    (avg coins.xs fun x => success (aux x) g) ≤
      keyOnlyScore coins aux g + 2 * singleDecision coins aux g + digestPairs coins aux g +
      (Nat.cast (2^133 : Nat) : R)⁻¹ := by
  have change := avgLe coins.xs fun x => avgLe pads.xs fun z => transfer (build (aux x) z g)
  simp only [avgAdd,avgConst _ posPads,avgConst _ pos] at change
  have cmp := averaged (backgrounds coins).xs (environment aux g)
    (prodPos _ _ pos (prodPos _ _ posPads posContext)) hq ht
  have step := OrderedAdd.add_le_add cmp (Preorder.le_refl (setupLoss R k))
  unfold backgrounds at step
  simp only [productMean,environment] at step
  have h := Preorder.le_trans change step
  rw [Semiring.add_assoc _ _ (setupLoss R k)] at h
  simp only [rawEq,keyOnlyScore,singleDecision,digestPairs,ordinaryLaw]
  refine Preorder.le_trans h (OrderedAdd.add_le_add (OrderedAdd.add_le_add
    (Preorder.le_refl _) ?_) (costLimit (bits := 785) hk (by decide +kernel) (by decide +kernel)))
  exact avgLe _ fun _ => avgLe _ fun _ => avgLe _ fun _ => collisionBound _

theorem comparison (pos : 0 < coins.xs.length)
    (hq : q ≤ 2^125) (ht : t ≤ 2^104) (hk : k ≤ 2^60) :
    (avg coins.xs fun x => finiteSuccess (aux x) g) ≤
      keyOnlyScore coins aux g + 2 * singleDecision coins aux g + digestPairs coins aux g +
      (Nat.cast (2^133 : Nat) : R)⁻¹ :=
  Preorder.le_trans (avgLe _ fun _ => finiteLe _ _)
    (commonBound coins aux g pos hq ht hk)

#print axioms commonBound
#print axioms comparison
end
end LatticePost.Stream
