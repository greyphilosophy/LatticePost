import StrongWork
import Direct128

/-! Two alternative bounds for strong unforgeability. The ordinary
    endpoint is a no-signing reader. The direct route avoids that premise.
    Each term refers to the clients derived from one given strategy. -/
namespace LatticePost.Strong
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

open FullColumn QuantumTarget
variable (coins : Space X m) (aux : X → Aux) (g : Wire.Strategy b R r t)
variable {w : Nat}

def ordinaryRate := RoundedBridge.ordinaryScore coins aux (RoundedBridge.publicReader aux g)
def decisionRate := RoundedBridge.gap coins aux (FullColumn.compile aux g)

theorem raw (pos : 0 < coins.xs.length) (hq : 3*r+1 ≤ 2^125) (ht : t ≤ 2^104) :
    success coins aux g ≤ ordinaryRate coins aux g + 2 * decisionRate coins aux g +
      sis coins aux g + collisions coins aux g + (eps R 918 + setupLoss R (2*r)) := by
  have first := comparison coins aux g
  have second := RoundedBridge.raw coins aux g pos hq ht
  unfold ordinaryRate decisionRate
  grind

theorem rounded (pos : 0 < coins.xs.length) (budget : original w r t ≤ 2^128)
    (ideal : DigestEstimate coins aux g) :
    RoundedBridge.charge w r t ≤ ceiling ∧ bill w r t ≤ ceiling ∧
    success coins aux g ≤ ordinaryRate coins aux g + 2 * decisionRate coins aux g +
      sis coins aux g + eps R 39 := by
  obtain ⟨room',step⟩ := RoundedBridge.witness128 coins aux g pos budget ideal
  refine ⟨room',(cost budget).1,?_⟩
  have first := comparison coins aux g
  unfold ordinaryRate decisionRate
  grind

theorem direct (pos : 0 < coins.xs.length) (budget : original w r t ≤ 2^128)
    (ideal : DirectWork.UniformDigest coins aux g) :
    DirectWork.cost .decision w r t ≤ ceiling ∧ DirectWork.cost .target w r t ≤ ceiling ∧
    bill w r t ≤ ceiling ∧
    success coins aux g ≤ DirectWork.succeed coins aux (DirectWork.target aux g) +
      DirectWork.distinguish coins (DirectWork.decision aux g) + sis coins aux g + eps R 39 := by
  obtain ⟨dc,tc,step⟩ := DirectWork.witness128 coins aux g pos budget ideal
  refine ⟨dc,tc,(cost budget).1,?_⟩
  have first := comparison coins aux g
  grind

/-- Relative success at the actual reduction costs. No fixed forgery
    probability threshold is needed. The conversion uses one run. -/
theorem transfer (pos : 0 < coins.xs.length) (budget : original w r t ≤ 2^128)
    (ideal : DigestEstimate coins aux g) {p loss : R}
    (win : p ≤ success coins aux g)
    (small : 2 * decisionRate coins aux g + sis coins aux g + eps R 39 ≤ loss) :
    p - loss ≤ ordinaryRate coins aux g := by
  have step := (rounded coins aux g pos budget ideal).2.2
  grind

theorem below (pos : 0 < coins.xs.length) (budget : original w r t ≤ 2^128)
    (ideal : DigestEstimate coins aux g)
    (rates : 16*(ordinaryRate coins aux g + 2*decisionRate coins aux g + sis coins aux g) ≤ 7) :
    2 * success coins aux g < 1 :=
  belowHalf (by decide +kernel) (rounded coins aux g pos budget ideal).2.2 rates

theorem noAttempts (g₀ : Wire.Strategy b R r 0) :
    success coins aux g₀ = wireSuccess coins aux g₀ := by
  have step (a : Matrix) (rho : Seed) (sk : Witness) (src : Wire.Source)
      (tree : Wire.Program b R) (u : I → R) (fit : Wire.WithinWire r 0 tree) :
      let pub := publicKey sk a
      run a rho sk src (fresh a rho pub src) tree [] u =
        Wire.playBytes a rho pub sk src tree [] u := by
    dsimp only
    clear g₀
    induction tree generalizing r u with
    | stop => rfl
    | submit => simp [run,Wire.playBytes,fresh]
    | read op next ih =>
      rw [run,Wire.playBytes]; exact ih _ fit.2
    | see bs lab next ih =>
      rw [run,Wire.playBytes]
      exact congrArg (sum bs.xs) (funext fun j => ih j _ (fit j))
    | attempt => exact False.elim (Nat.lt_irrefl _ fit.1)
  simp only [success,wireSuccess,Wire.success]
  apply congrArg (avg coins.xs)
  funext x
  apply congrArg sampleRaw
  funext z mat small root key
  exact congrArg (killed _) (congrArg (avg tables.xs) (funext fun h => step _ _ _ _ _ _ (g₀.cap _)))

#print axioms raw
#print axioms rounded
#print axioms direct
#print axioms transfer
#print axioms below
#print axioms noAttempts
end
end LatticePost.Strong
