import QuantumReal
import QuantumBudget

/-! A single decision experiment and the ordinary key-only comparison.
    Both execute a single branch. The test needs no secret witness. -/
namespace LatticePost.QuantumForgery
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n k : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

variable {q t : Nat} {O : Type} (g : Case b R q t)

/-- Complement the terminal verdict, including aborts and filtered outputs. -/
def decline (judge : O → Option Check) (base : Oracle) : Client b R O → (I → R) → R
  | .abort, u => energy (coords b) u
  | .send o, u =>
      match judge o with
      | none => energy (coords b) u
      | some c => if c.accept (base c.input) then 0 else energy (coords b) u
  | .read r next, u => decline judge base next ((Adaptive.gate r base).act u)
  | .see bs lab next, u => sum bs.xs fun j => decline judge base (next j) (part lab j u)
  | .sample next, u => avg Wide.bundles.xs fun z => avg seeds.xs fun v =>
      decline judge base (next z v) u

theorem complement (judge : O → Option Check) (base : Oracle)
    (tree : Client b R O) (u : I → R) :
    eval judge base tree u + decline judge base tree u = energy (coords b) u := by
  induction tree generalizing u with
  | abort => rw [eval,decline]; grind
  | send o =>
    rw [eval,decline]
    cases judge o with
    | none => rw [value]; grind
    | some c => simp only [value,winValue]; split <;> grind
  | read r next ih => rw [eval,decline,ih,Gate.preserve]
  | see bs lab next ih =>
    rw [eval,decline,← sumAdd]
    simp only [ih,part,Hidden.partition]
  | sample next ih =>
    rw [eval,decline,← avgAdd]
    simp only [← avgAdd,ih,avgConst _ seedCount,avgConst _ Wide.nonempty]

def other (a : Matrix) (p : Ordinary.Public) : R :=
  avg Ordinary.coins.xs fun v => avg tables.xs fun h =>
    decline (ordinary a p g.expand (g.digest a p)) h (reader g a p v) (g.start a p)

theorem both (a : Matrix) (p : Ordinary.Public) : keyOnly g a p + other g a p = 1 := by
  simp only [keyOnly,other,← avgAdd,complement,g.norm,avgConst _ oracleCount,avgConst _ coinCount]

/-- On input (A,t) flip a fair coin. Either check the local verdict
    or accept exactly when the rounded-key branch fails. -/
def pairedTest (a : Matrix) (t : Relation) : R :=
  (2:R)⁻¹ * (fullScore g a t + other g a (Ordinary.compress t))

theorem pairedAt (a : Matrix) (k : Relation) :
    2 * pairedTest g a k = 1 + fullScore g a k - rounded g a k := by
  have h := both g a (Ordinary.compress k)
  have inv := Field.inv_mul_cancel (by grind : (2:R) ≠ 0)
  unfold pairedTest rounded
  grind

private theorem pairedMean {xs : List X} (hx : 0 < xs.length) {r s u : X → R}
    (h : ∀ x, 2 * r x = 1 + s x - u x) :
    2 * avg xs r = 1 + avg xs s - avg xs u := by
  rw [← avgMul]
  simp only [h,avgSub,avgAdd,avgConst _ hx]

theorem structuredPair :
    2 * structured (pairedTest g) = 1 + structured (fullScore g) - structured (rounded g) :=
  pairedMean secretCount fun _ => pairedMean setupCount fun _ => pairedAt g _ _

theorem uniformPair :
    2 * uniform (pairedTest g) = 1 + uniform (fullScore g) - uniform (rounded g) :=
  pairedMean setupCount fun _ => pairedMean columnCount fun _ => pairedAt g _ _

def advantage (test : Test R) :=
  let diff := structured test - uniform test
  if 0 ≤ diff then diff else -diff

theorem advantageBound (test : Test R) : structured test - uniform test ≤ advantage test := by
  unfold advantage
  dsimp only
  split <;> grind

/-- All probabilities here are defined by games. There are no assumed
    simulation, coupling, split, decision-gap or collision inequalities. -/
theorem comparison (hq : q ≤ 2^125) (ht : t ≤ 2^104) :
    lp g ≤ structured (rounded g) + 2 * advantage (pairedTest g) +
      uniform (pairScore g) + (Nat.cast (2^918 : Nat) : R)⁻¹ :=
  QuantumBudget.paired (replacement g hq ht)
    ((uniformSplit g).trans (Semiring.add_comm _ _)) (structuredPair g)
    (uniformPair g) (advantageBound _)

theorem halfSuccess (hq : q ≤ 2^125) (ht : t ≤ 2^104)
    (small : 8 * (uniform (pairScore g) + (Nat.cast (2^918 : Nat) : R)⁻¹) < 1)
    (success : 1 ≤ 2 * lp g) :
    1 ≤ 4 * structured (rounded g) ∨ 1 ≤ 16 * advantage (pairedTest g) :=
  QuantumBudget.alternative (by rw [← Semiring.add_assoc]; exact comparison g hq ht)
    small success

#print axioms complement
#print axioms both
#print axioms pairedAt
#print axioms structuredPair
#print axioms uniformPair
#print axioms comparison
#print axioms halfSuccess
end
end LatticePost.QuantumForgery
