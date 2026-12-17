import Theorem3

/-! Conditional lifting of a rounded ML-DSA-65 public column.
    The auxiliary draw has a multiple of all three possible cell sizes.
    Swapping within-cell ranks is an involution on full inputs and coins. -/
namespace LatticePost.Ordinary
open Classical PointMass ClassicalGame Transform Bounds Forgery
noncomputable section
set_option exponentiation.threshold 42000

abbrev High := Fin 1024
abbrev Public := Fin 1536 → High
abbrev Coin := Fin 33562624
abbrev Coins := Fin 1536 → Coin

def bucket (x : F) : High := ⟨(x.val + 4095)/8192,by omega⟩
def first (k : High) := 8192*k.val - 4095
def span (k : High) := if k.val = 0 then 4097 else if k.val = 1023 then 4096 else 8192

theorem cell (x : F) (k : High) :
    bucket x = k ↔ first k ≤ x.val ∧ x.val < first k + span k := by
  rw [Fin.ext_iff]
  simp only [first,span,bucket]
  split <;> try split
  all_goals omega

private theorem inRange (k : High) (v : Coin) :
    first k ≤ first k + v.val % span k ∧ first k + v.val % span k < first k + span k ∧
      first k + v.val % span k < 8380417 := by
  unfold first span
  split <;> try split
  all_goals omega

def fill (k : High) (v : Coin) : F :=
  ⟨first k + v.val % span k, (inRange k v).2.2⟩

theorem bucketFill (k : High) (v : Coin) : bucket (fill k v) = k :=
  (cell _ _).mpr ⟨(inRange k v).1,(inRange k v).2.1⟩

private theorem options (k : High) : span k = 4097 ∨ span k = 4096 ∨ span k = 8192 := by
  unfold span
  split <;> try split
  all_goals omega

private def back (x : F) (v : Coin) : Coin :=
  let k := bucket x
  ⟨v.val - v.val % span k + (x.val - first k), by
    have h := (cell x (bucket x)).mp rfl
    unfold k
    rcases options (bucket x) with e|e|e <;> rw [e] at h ⊢ <;> omega⟩

private theorem exchange (x : F) (v : Coin) :
    fill (bucket (fill (bucket x) v)) (back x v) = x ∧
      back (fill (bucket x) v) (back x v) = v := by
  rw [bucketFill,Fin.ext_iff,Fin.ext_iff]
  have h := (cell x (bucket x)).mp rfl
  simp only [back,bucketFill]
  simp only [fill]
  rcases options (bucket x) with e|e|e <;> rw [e] at h ⊢ <;> omega

def compress (t : Relation) : Public := fun i => bucket (t i)
def liftKey (p : Public) (v : Coins) : Relation := fun i => fill (p i) (v i)
def highTerm (p : Public) : Full :=
  fun r i => 8192 * ((p (output r i)).val : Int)

theorem roundTrip (p : Public) (v : Coins) : compress (liftKey p v) = p :=
  funext fun i => bucketFill (p i) (v i)

theorem publicTerm (t : Relation) :
    rounded (Recovery.full t) = highTerm (compress t) := by
  funext r i
  simp only [rounded,Recovery.full,highTerm,compress,bucket]
  omega

private def swap (p : Relation × Coins) : Relation × Coins :=
  (liftKey (compress p.1) p.2,fun i => back (p.1 i) (p.2 i))

private theorem twice (p : Relation × Coins) : swap (swap p) = p :=
  Prod.ext (funext fun i => (exchange (p.1 i) (p.2 i)).1)
    (funext fun i => (exchange (p.1 i) (p.2 i)).2)

/-- Expose the same involution to probability models with scalar weights. -/
theorem rankCoupling : ∃ w : Relation × Coins → Relation × Coins,
    (∀ y, w (w y) = y) ∧ ∀ y, (w y).1 = liftKey (compress y.1) y.2 :=
  ⟨swap,twice,fun _ => rfl⟩

def columns := tuples 1536 8380417
def coins := tuples 1536 33562624
def lifts := 33562624^1536

/-- Only the first input column is uniform here. No assertion is
    made about the conditional law of an actual structured column. -/
theorem uniformLift (test : Relation → Nat) :
    total columns.xs (fun t => total coins.xs (fun v => test (liftKey (compress t) v))) =
      total columns.xs test * lifts := by
  have h := reindex (product columns coins) swap swap twice twice (fun p => test p.1)
  rw [prodSum,prodSum] at h
  have r (t : Relation) : total coins.xs (fun _ => test t) = test t * lifts := by
    rw [constant,coins.size,Nat.mul_comm]
    rfl
  rw [scale]
  simp only [r] at h
  exact h

#print axioms cell
#print axioms roundTrip
#print axioms publicTerm
#print axioms rankCoupling
#print axioms uniformLift

end
end LatticePost.Ordinary
