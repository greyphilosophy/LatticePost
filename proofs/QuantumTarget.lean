import QuantumCollision
import PolynomialTarget

/-! A tighter seed-based target for the measured output of a quantum client.
    The judge gets a public matrix, an independent last column, an expansion
    function and a single original oracle reply. It sees no signing history. -/
namespace LatticePost.QuantumTarget
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery
noncomputable section
set_option exponentiation.threshold 42000
theorem noHint (x : Int) :
    -261888 ≤ center (523776 * useHint false x - x) ∧
      center (523776 * useHint false x - x) ≤ 261888 := by
  have hh : high x = (x % 8380417 + 261887) / 523776 ∨
      high x = (x % 8380417 + 261887) / 523776 - 16 := by
    unfold high; omega
  simp only [useHint,Bool.false_eq_true,if_false,center]
  rcases hh with hh|hh <;> omega

theorem smallError (t : Relation) (v : Full) (h : Hint) (c : Challenge)
    (r : Row) (i : Index) (off : h (output r i) = false) :
    -462592 ≤ Forgery.error t v h c r i ∧ Forgery.error t v h c r i ≤ 462592 := by
  have tiny : Forgery.Bounded (t0 (Recovery.full t) r) 4096 := by intro j; unfold t0; omega
  have shift := Forgery.actionBound _ _ tiny c i
  have dist := noHint (v r i)
  rw [Forgery.error,off]
  omega

structure Offer where
  vector : Forgery.Answer
  seed : Seeds
  marked : Hint

/-- The 55 exceptions can occur anywhere in the six polynomials. -/
def Shape (o : Offer) : Prop :=
  Forgery.ResponseBound o.vector.z ∧ (digits 1536).xs.countP o.marked ≤ 55 ∧
    ∀ r i, o.marked (output r i) = false →
      -462592 ≤ o.vector.u r i ∧ o.vector.u r i ≤ 462592

def offer (a : Matrix) (col : Relation) (f : Expand) (mu : Digest) (s : Signature) : Offer :=
  ⟨Forgery.answer a (Forgery.neg col) f mu s,s.1,s.2.2⟩

/-- The constant oracle here supplies a single value. The actual read
    in `judge` is at the declared input, checked against the syndrome. -/
def accepts (a : Matrix) (col : Relation) (f : Expand) (o : Offer) (v : Seeds) : Prop :=
  o.seed = v ∧ Shape o ∧ Forgery.Target a col f (fun _ => v) o.vector

def judge (a : Matrix) (col : Relation) (f : Expand) : Option Offer → Option Check
  | none => none
  | some o => some ⟨o.vector.input, fun v => decide (accepts a col f o v)⟩

theorem checked (a : Matrix) (col : Relation) (f : Expand) (o : Offer) (base : Oracle) :
    accepts a col f o (base o.vector.input) ↔
      o.seed = base o.vector.input ∧ Shape o ∧ Forgery.Target a col f base o.vector := Iff.rfl

theorem syndrome (a : Matrix) (col : Relation) (f : Expand) (o : Offer) (v : Seeds)
    (ok : accepts a col f o v) :
    Direct.label o.vector.input = (o.vector.input.1,Direct.syndrome a col o.vector) :=
  Direct.syndromeEq a col o.vector ok.2.2.2.2

theorem iffPass (a : Matrix) (col : Relation) (f : Expand) (mu : Digest)
    (s : Signature) (base : Oracle) :
    let o := offer a col f mu s
    accepts a col f o (base o.vector.input) ↔
      Forgery.ResponseBound s.2.1 ∧ (digits 1536).xs.countP s.2.2 ≤ 55 ∧
      s.1 = base (Ordinary.checkPoint a (Ordinary.compress (Forgery.neg col)) f mu s) := by
  dsimp only
  rw [checked,← Ordinary.pointEq]
  constructor
  · intro h
    exact ⟨h.2.1.1,h.2.1.2.1,h.1⟩
  · rintro ⟨zok,wt,seed⟩
    exact ⟨seed,⟨zok,wt,smallError _ _ _ _⟩,Forgery.targetOfCheck a col f mu s base zok seed⟩

#print axioms noHint
#print axioms smallError
#print axioms checked
#print axioms syndrome
#print axioms iffPass
end
end LatticePost.QuantumTarget
