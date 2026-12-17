import FullColumnKeys
import Conditional128

/-! Give a key-only reader one fresh compatible column per run. The
    public reader has no argument for the actual low digits. The pass
    probabilities below include the original challenge table. -/
namespace LatticePost.RoundedBridge
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open FullColumn

abbrev Settings (X : Type) := X × Pads × Context

structure Reader (b : Space I n) (R X : Type) [Field R] [LinearOrder R] [OrderedRing R] where
  start : Settings X → Matrix → Ordinary.Public → Ordinary.Coins → I → R
  norm : ∀ z a pub v, energy (coords b) (start z a pub v) = 1
  tree : Settings X → Matrix → Ordinary.Public → Ordinary.Coins → Client b R Submission

def lift (p : Player b R X) : Reader b R X where
  start z a pub v := p.start z a (Ordinary.liftKey pub v)
  norm z a pub v := p.norm z a (Ordinary.liftKey pub v)
  tree z a pub v := p.tree z a (Ordinary.liftKey pub v)

variable (coins : Space X m) (aux : X → Aux)

def check (z : Settings X) (a : Matrix) (pub : Ordinary.Public) :=
  ordinary a pub (expansion (aux z.1)) (digest (aux z.1) z.2.2.1 pub)

def atFull (p : Player b R X) (z : Settings X) (a : Matrix) (col : Relation) :=
  avg tables.xs fun h => eval (check aux z a (Ordinary.compress col)) h
    (p.tree z a col) (p.start z a col)

def atPublic (p : Reader b R X) (z : Settings X) (a : Matrix) (pub : Ordinary.Public) :=
  avg Ordinary.coins.xs fun v => avg tables.xs fun h => eval (check aux z a pub) h
    (p.tree z a pub v) (p.start z a pub v)

def publicScore (p : Reader b R X) :=
  avg (backgrounds coins).xs fun z => structured fun a col =>
    atPublic aux p z a (Ordinary.compress col)

variable (p : Player b R X) (z : Settings X) (a : Matrix)

theorem resample (pub : Ordinary.Public) : atPublic aux (lift p) z a pub =
    avg Ordinary.coins.xs (fun v => atFull aux p z a (Ordinary.liftKey pub v)) := by
  simp only [atPublic,lift,atFull,Ordinary.roundTrip]

theorem uniformRow :
    (avg Ordinary.columns.xs fun col => atPublic aux (lift p) z a (Ordinary.compress col)) =
    avg Ordinary.columns.xs (atFull aux p z a) := by
  simp only [resample]
  exact weightedLift _

/-- Use a genuine run with its original verdict or a lifted run with
    its verdict complemented. The complementary event includes aborts. -/
def miss (pub : Ordinary.Public) :=
  avg Ordinary.coins.xs fun v => avg tables.xs fun h =>
    decline (check aux z a pub) h ((lift p).tree z a pub v) ((lift p).start z a pub v)

theorem complementLaw (pub : Ordinary.Public) :
    atPublic aux (lift p) z a pub + miss aux p z a pub = 1 := by
  simp only [atPublic,miss,← avgAdd,QuantumForgery.complement,(lift p).norm,avgConst _ oracleCount,avgConst _ coinCount]

def paired (col : Relation) :=
  (2:R)⁻¹ * (atFull aux p z a col + miss aux p z a (Ordinary.compress col))

theorem pointwise (col : Relation) :
    2 * paired aux p z a col = 1 + atFull aux p z a col -
      atPublic aux (lift p) z a (Ordinary.compress col) := by
  have h := complementLaw aux p z a (Ordinary.compress col)
  have inv := Field.inv_mul_cancel (by grind : (2:R) ≠ 0)
  unfold paired
  grind

#print axioms resample
#print axioms uniformRow
#print axioms complementLaw
#print axioms pointwise
end
end LatticePost.RoundedBridge
