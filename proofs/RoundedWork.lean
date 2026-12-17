import RoundedWire

/-! Price the one-run comparison. Both arms start the same reader once,
    with either the given column or one compatible private sample. -/
namespace LatticePost.RoundedBridge
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open FullColumn

theorem sameCost {c : Prices} {cap k : Nat} {tree : Client b R Submission}
    (fit : Funded c cap k tree) : Funded c cap k (sendBytes tree) := by
  induction fit with
  | abort => exact .abort _
  | send _ _ paid => exact .send _ _ paid
  | see _ _ _ _ _ ih => exact .see _ _ _ _ ih
  | outside _ _ _ _ _ _ _ _ size _ ih => exact .outside _ _ _ _ _ _ _ _ size ih
  | sample _ _ _ ih => exact .sample _ _ ih

/-- Reserve one fixed charge for public expansion, reading the key,
    sampling, final output conversion and binary control. -/
def supplement := 2^24

def charge (w r t : Nat) := charged w r t + supplement

theorem fitsBudget {w : Nat} (budget : original w r t ≤ 2^128) :
    charge w r t ≤ ceiling := by
  have ht := (room w budget).2.1
  rw [charge,expandWork]
  unfold original at budget ⊢
  unfold supplement ceiling
  omega

variable (aux : X → Aux) (g : Wire.Strategy b R r t)

theorem paths (z : Settings X) (a : Matrix) (pub : Ordinary.Public) (v : Ordinary.Coins) :
    let p := prices exampleRates .trie .target t
    let c := (publicReader aux g).tree z a pub v
    Funded p t (Resources.allowance p r t) c ∧
    Funded p t (Resources.allowance p r t) (sendBytes c) ∧
    Limited (3*r+1) t (sendBytes c) := by
  have h := scheduled aux g (w := 0) (Nat.le_refl _) z a (Ordinary.liftKey pub v)
  exact ⟨h.2.1,sameCost h.2.1,preserve _ h.2.2⟩

theorem genuine (z : Settings X) (a : Matrix) (col : Relation) :
    let p := prices exampleRates .trie .target t
    let c := (FullColumn.compile aux g).tree z a col
    Funded p t (Resources.allowance p r t) c ∧ Limited (3*r+1) t c :=
  (scheduled aux g (w := 0) (Nat.le_refl _) z a col).2

/-- One concrete option to realize the lift distribution approximately.
    Reject the incomplete residue block at the high end of a 128-bit word.
    Two failed words for any coordinate have negligible union probability.
    The public-key theorem itself uses exact uniform coins. -/
theorem coinArithmetic :
    33562624 = 4097*8192 ∧ 33562624 % 4096 = 0 ∧
    1536 * (2^128 % 33562624)^2 * 2^195 < (2^128)^2 ∧
    1536*256 + 30*262144 + 2^22 < supplement := by decide +kernel

#print axioms sameCost
#print axioms fitsBudget
#print axioms paths
#print axioms genuine
#print axioms coinArithmetic
end
end LatticePost.RoundedBridge
