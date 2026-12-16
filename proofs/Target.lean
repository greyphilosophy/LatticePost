import Witness

/-!
The seed-based self-target event of §7. Represent a six-column matrix by
its first five columns in NTT coordinates and the last in coefficients.
Both components are independently uniform in the target experiment.
-/
namespace LatticePost.Forgery
open ClassicalGame PointMass Transform Bounds
open Classical
noncomputable section
set_option exponentiation.threshold 30000

/-- Negation is a permutation of the last column. -/
def neg (t : Relation) : Relation := fun j => residue (-(t j).val : Int)

theorem negNeg (t : Relation) : neg (neg t) = t := by
  funext j
  apply Fin.ext
  simp only [neg,residue]
  omega

def rounded (t : Full) : Full := fun r i => 8192*((t r i + 4095)/8192)

private theorem splitColumn (b : Relation) (r : Row) (i : Index) :
    (rounded (Recovery.full (neg b)) r i + t0 (Recovery.full (neg b)) r i +
      Recovery.full b r i) % 8380417 = 0 := by
  simp only [rounded,t0,Recovery.full,neg,residue]
  omega

def Bounded (x : Signed) (d : Int) := ∀ i, -d ≤ x i ∧ x i ≤ d

private theorem rollBound (x : Signed) (d : Int) (h : Bounded x d) (n : Nat) :
    Bounded (roll x n) d := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro i
    cases i using Fin.cases with
    | zero =>
      have := ih (Fin.last 255)
      change -d ≤ -roll x n (Fin.last 255) ∧ -roll x n (Fin.last 255) ≤ d
      omega
    | succ k => exact ih k.castSucc

theorem actionBound (x : Signed) (d : Int) (h : Bounded x d) (c : Challenge) :
    Bounded (action x c.val) (49*d) := by
  intro i
  have aux (ts : List Term) :
      -((ts.length : Int)*d) ≤ action x ts i ∧ action x ts i ≤ (ts.length : Int)*d := by
    induction ts with
    | nil => simp [action]
    | cons e ts ih =>
      have := rollBound x d h e.1.val i
      simp only [List.length_cons,action,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
      split <;> omega
  have e := aux c.val
  rw [c.property] at e
  exact e

private def SumZero (x y z : Signed) := ∀ i, (x i + y i + z i) % 8380417 = 0

private theorem rollZero (x y z : Signed) (h : SumZero x y z) (n : Nat) :
    SumZero (roll x n) (roll y n) (roll z n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro i
    cases i using Fin.cases with
    | zero =>
      have := ih (Fin.last 255)
      change (-roll x n (Fin.last 255) + -roll y n (Fin.last 255) +
        -roll z n (Fin.last 255)) % 8380417 = 0
      omega
    | succ k => exact ih k.castSucc

private theorem actionZero (x y z : Signed) (h : SumZero x y z) (ts : List Term) :
    SumZero (action x ts) (action y ts) (action z ts) := by
  induction ts with
  | nil => intro i; simp [action]
  | cons e ts ih =>
    intro i
    have := rollZero x y z h e.1.val i
    have prev := ih i
    simp only [action]
    split <;> omega

/-- The verifier computes r' using only the rounded relation. -/
def verification (a : Matrix) (t : Relation) (z : Vector) (c : Challenge) : Full :=
  fun r i => mat a z r i - action (rounded (Recovery.full t) r) c.val i

private def digit (h : Bool) (v : Int) : Fin 16 :=
  ⟨(useHint h v).toNat,by unfold useHint high; split <;> (try split) <;> omega⟩

private theorem digitValue (h : Bool) (v : Int) :
    ((digit h v).val : Int) = useHint h v := by
  simp only [digit]
  unfold useHint high
  split <;> (try split) <;> omega

def highDigits (v : Full) (h : Hint) : Digits :=
  fun j => digit (h j) (flatten v j)

theorem readDigit (v : Full) (h : Hint) (r : Row) (i : Index) :
    ((highDigits v h (output r i)).val : Int) = useHint (h (output r i)) (v r i) := by
  have er : (⟨(output r i).val/256,by omega⟩ : Row) = r :=
    Fin.ext (by simp only [output]; omega)
  have ei : (⟨(output r i).val%256,by omega⟩ : Index) = i :=
    Fin.ext (by simp only [output]; omega)
  simp only [highDigits,digitValue,flatten,er,ei]

def point (a : Matrix) (t : Relation) (f : Expand) (mu : Digest) (s : Signature) : Input :=
  (mu,highDigits (verification a t s.2.1 (f s.1)) s.2.2)

structure Answer where
  input : Input
  u : Full
  z : Vector
  c : Challenge

/-- Multiplying the unit polynomial by the list of signed monomials
    represents c itself, even when the expansion contains repeated terms. -/
def unitPoly : Signed := fun i => if i.val = 0 then 1 else 0

def Short (s : Answer) : Prop :=
  (∀ r, Bounded (s.u r) 724481) ∧ (∀ i, -724481 ≤ s.z i ∧ s.z i ≤ 724481) ∧
  Bounded (action unitPoly s.c.val) 724481

/-- b is the independently sampled sixth column. The target is checked
    against the original oracle, independently of the verification code. -/
def Target (a : Matrix) (b : Relation) (f : Expand) (base : Oracle) (s : Answer) : Prop :=
  s.c = f (base s.input) ∧ Short s ∧ ∀ r i,
    (s.u r i + mat a s.z r i + action (Recovery.full b r) s.c.val i) % 8380417 =
    (523776 * ((s.input.2 (output r i)).val : Int)) % 8380417

def error (t : Relation) (v : Full) (h : Hint) (c : Challenge) : Full :=
  fun r i => center (523776 * useHint (h (output r i)) (v r i) - v r i) +
    action (t0 (Recovery.full t) r) c.val i

def answer (a : Matrix) (t : Relation) (f : Expand) (mu : Digest) (s : Signature) : Answer :=
  ⟨point a t f mu s,
   error t (verification a t s.2.1 (f s.1)) s.2.2 (f s.1),s.2.1,f s.1⟩

theorem shortU (t : Relation) (v : Full) (h : Hint) (c : Challenge) (r : Row) :
    Bounded (error t v h c r) 724481 := by
  have small : Bounded (t0 (Recovery.full t) r) 4096 := by intro i; unfold t0; omega
  intro i
  have e := actionBound _ _ small c i
  have d := hintDistance (v r i) (h (output r i))
  unfold error
  omega

def ResponseBound (z : Vector) := ∀ i, -524091 ≤ z i ∧ z i ≤ 524091

theorem targetOfCheck (a : Matrix) (b : Relation) (f : Expand) (mu : Digest)
    (s : Signature) (base : Oracle) (zok : ResponseBound s.2.1)
    (eq : s.1 = base (point a (neg b) f mu s)) :
    Target a b f base (answer a (neg b) f mu s) := by
  refine ⟨congrArg f eq,⟨shortU _ _ _ _,?_,?_⟩,?_⟩
  · intro i
    change -724481 ≤ s.2.1 i ∧ s.2.1 i ≤ 724481
    have := zok i
    omega
  · have hu : Bounded unitPoly 1 := by intro i; unfold unitPoly; split <;> omega
    intro i
    have := actionBound _ _ hu (f s.1) i
    change -724481 ≤ action unitPoly (f s.1).val i ∧ action unitPoly (f s.1).val i ≤ 724481
    omega
  · intro r i
    have e := actionZero _ _ _ (splitColumn b r) (f s.1).val i
    simp only [answer,point,readDigit,error,verification,center]
    omega

#print axioms negNeg
#print axioms shortU
#print axioms targetOfCheck

end
end LatticePost.Forgery
