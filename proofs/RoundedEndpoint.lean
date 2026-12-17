import RoundedTradeoff

/-! Identify the ordinary byte score in both reductions. With zero
    signing attempts, only the hidden setup charge remains. -/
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

theorem sameEndpoint :
    ordinaryScore coins aux (publicReader aux g) =
      Stream.keyOnlyScore coins aux (Wire.compileWire g) := by
  rw [ordinaryEq,same]
  have h (z : Settings X) (a : Matrix) (pub : Ordinary.Public) :
      atPublic aux (publicReader aux g) z a pub =
        keyOnly (environment aux (Wire.compileWire g) z) a pub := by
    simp only [atPublic,publicReader,lift,FullColumn.compile,Ordinary.roundTrip,keyOnly,QuantumForgery.reader]
    simp only [check,environment,wrap,build]
  simp only [publicScore,backgrounds,productMean,h,keyOnlyScore,ordinaryLaw,environment]
  rfl

theorem withoutAttempts (pos : 0 < coins.xs.length) (g₀ : Wire.Strategy b R r 0) :
    wireSuccess coins aux g₀ ≤
      ordinaryScore coins aux (publicReader aux g₀) + setupLoss R (2*r) := by
  rw [sameEndpoint]
  let p := Wire.compileWire g₀
  have change := avgLe coins.xs fun x => avgLe pads.xs fun z => Seeded.transfer (build (aux x) z p)
  simp only [avgAdd,avgConst _ posPads,avgConst _ pos,reference,noSigning] at change
  have first := avgLe coins.xs fun x => finiteLe (aux x) p
  simp only [rawEq] at first
  simp only [wireSuccess,Wire.successEq,keyOnlyScore,ordinaryLaw]
  exact Preorder.le_trans first change

/-- The small-probability goal uses a different workload and premises. -/
theorem probability128 (pos : 0 < coins.xs.length) (hr : r ≤ 2^59) (ht : t ≤ 2^104)
    (ideal : DigestEstimate coins aux g)
    (secure : ordinaryScore coins aux (publicReader aux g) +
        2 * gap coins aux (FullColumn.compile aux g) ≤ 31 * eps R 133) :
    wireSuccess coins aux g ≤ eps R 128 := by
  rw [ordinaryEq] at secure
  exact FullColumn.probability128 coins aux g pos hr ht ideal
    (Preorder.le_trans (standardBound coins aux (FullColumn.compile aux g) pos) secure)

#print axioms sameEndpoint
#print axioms withoutAttempts
#print axioms probability128
end
end LatticePost.RoundedBridge
