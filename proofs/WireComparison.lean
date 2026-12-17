import WireGame

/-! Transfer the single-test comparison to arbitrary raw SHAKE input queries. -/
namespace LatticePost.Wire
open Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

variable {r t : Nat} (e : Aux) (g : Wire.Strategy b R r t)

def success := sampleRaw fun z mat small root key =>
  let x := small key.2.1
  let pub := publicKey x (mat key.1)
  let pk := publicBytes key.1 pub
  killed (ready z key) (avg tables.xs fun h =>
    playBytes (mat key.1) key.1 pub x (external e root z h) (g.search pk) [] (g.initial pk))

theorem successEq : success e g = finiteSuccess e (compileWire g) := by
  simp only [success,playEq,finiteSuccess,compileWire,toFrames,List.map_nil]

theorem comparison (coins : Space X m) (aux : X → Aux) (pos : 0 < coins.xs.length)
    (hr : r ≤ 2^59) (ht : t ≤ 2^104) :
    (avg coins.xs fun x => success (aux x) g) ≤
      keyOnlyScore coins aux (compileWire g) + 2 * singleDecision coins aux (compileWire g) +
      digestPairs coins aux (compileWire g) + (Nat.cast (2^133 : Nat) : R)⁻¹ := by
  simp only [successEq]
  exact Stream.comparison coins aux (compileWire g) pos (by omega) ht (by omega)

#print axioms successEq
#print axioms comparison
end
end LatticePost.Wire
