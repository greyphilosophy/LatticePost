import HiddenWeights

/-!
Algebra for the conditional quantum comparison in docs/production.md.
The score identities, translation of oracle calls into the query model,
and collision bound are premises. We check both a published adaptive
reprogramming estimate and the separate finite-circuit allocation.
-/
namespace LatticePost.QuantumBudget
open Lean.Grind
variable {R : Type} [CommRing R] [LinearOrder R] [OrderedRing R]

/-- The same random choice between a test and the complement of the
    second test is used on structured and uniform MLWE inputs. -/
theorem paired {lp s u v ordinary collision loss yes no adv : R}
    (switch : lp ≤ s + loss) (split : u = collision + v)
    (structured : 2 * yes = 1 + s - ordinary)
    (uniform : 2 * no = 1 + u - v)
    (gap : yes - no ≤ adv) :
    lp ≤ ordinary + 2 * adv + collision + loss := by grind

/-- If the combined overhead is below 1/8, half-success must give
    quarter-success in ordinary forgery or at least 1/16 MLWE advantage. -/
theorem alternative {lp ordinary adv cost : R}
    (bound : lp ≤ ordinary + 2 * adv + cost) (overhead : 8 * cost < 1)
    (win : 1 ≤ 2 * lp) : 1 ≤ 4 * ordinary ∨ 1 ≤ 16 * adv := by grind

/- Exact integer upper bounds, all measured in units of 2^(-2301).
   The simulation bound charges one square root rounded upward. -/
set_option exponentiation.threshold 5000
def unit : Nat := 2^2301
def attempts : Nat := 2^104
def j : Nat := 2^128
def root : Nat := 2^(2301-1086)
def simulation := attempts * (root + j/2 + 4*j^2)
def hidden (k : Nat) := 4*k^2 * (2^(2301-256) + 2^(2301-512))
def digest (readsPlusOne : Nat) := 4096 * readsPlusOne^3 * 2^(2301-512)
def buffers :=
  attempts*(2^(2301-317) + 2^(2301-325)) + 30*2^(2301-586) +
    11*2^(2301-285) + simulation
def overhead (k r : Nat) := hidden k + digest r + simulation + buffers

theorem simulationBudget :
    4*(2^125 + attempts + 1) ≤ j ∧ j*unit ≤ root^2 ∧ j = 2*(j/2) ∧
    simulation*2^981 < unit ∧ buffers*2^212 < unit := by decide +kernel

theorem probabilityBudget :
    overhead (2^60) (2^105) * 2^133 < unit ∧
    (overhead (2^60) (2^105) + 3*2^(2301-131))*2^128 < unit := by decide +kernel

theorem largerBudget :
    overhead (2^125) (2^126) * 8 < unit ∧
    hidden (2^64)*2^125 < unit ∧ unit < hidden (2^64)*2^126 ∧
    unit ≤ hidden (2^128) := by decide +kernel

/- The finite-circuit variant uses s = 2^1021. All terms below are
   integer numerators over unit, including the extra simulation charge
   for the finite challenge buffer event. -/
def slack := 2^1021
def announcedCost := unit/slack + 4*slack*j^2
def circuitSimulation := attempts * (announcedCost + 4*j^2)
def circuitBuffers := attempts*(2^(2301-317) + 2^(2301-325)) + 30*2^(2301-586) +
    11*2^(2301-285) + circuitSimulation
def circuitOverhead (k r : Nat) := hidden k + digest r + circuitSimulation + circuitBuffers

theorem circuitBudget :
    0 < slack ∧ unit = slack * (unit/slack) ∧
    announcedCost * slack = unit + 4*slack^2*j^2 ∧
    circuitSimulation*2^916 < unit ∧ circuitBuffers*2^212 < unit ∧
    circuitOverhead (2^60) (2^105) * 2^133 < unit ∧
    (circuitOverhead (2^60) (2^105) + 3*2^(2301-131))*2^128 < unit ∧
    circuitOverhead (2^125) (2^126) * 8 < unit := by decide +kernel

set_option exponentiation.threshold 16000 in
/-- A direct statistical substitution for a deterministic 256-bit seed
    cannot justify an ideal mask. Even the smallest source has this size.
    The pseudorandomness assumption concerns efficient observers. -/
theorem maskSupport : (2 : Nat)^256 * 2^14146 < 2439^1280 := by decide +kernel

#print axioms paired
#print axioms alternative
#print axioms simulationBudget
#print axioms probabilityBudget
#print axioms largerBudget
#print axioms circuitBudget
#print axioms maskSupport
end LatticePost.QuantumBudget
