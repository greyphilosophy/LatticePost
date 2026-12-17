import Kernel

/-! The two-run solver on a fixed matrix and fixed signing and strategy tapes. -/
namespace LatticePost.Fork
open ClassicalGame PointMass ClassicalStep
open Classical
noncomputable section
open Transform Bounds Forgery
set_option exponentiation.threshold 30000

abbrev Reader := Tree Input Seeds (Option Answer)

def inputs := product (tuples 64 256) (tuples 1536 16)

def validAnswer (a : Matrix) (b : Relation) (f : Expand) (h : Oracle) :
    Option Answer → Option Answer
  | none => none
  | some s => if Target a b f h s then some s else none

def result (a : Matrix) (b : Relation) (f : Expand) (p : Reader) (h : Oracle) :=
  validAnswer a b f h (run h p)

def tag (a : Matrix) (b : Relation) (f : Expand) (p : Reader) (h : Oracle) :=
  (result a b f p h).map Answer.input

def Covers (p : Reader) : Prop :=
  ∀ h s, run h p = some s → s.input ∈ reads h p

theorem fromTag (a : Matrix) (b : Relation) (f : Expand) (p : Reader) (h : Oracle)
    (x : Input) (e : tag a b f p h = some x) :
    ∃ s, result a b f p h = some s ∧ run h p = some s ∧ s.input = x ∧ Target a b f h s := by
  unfold tag result at e
  cases r : run h p with
  | none => simp [r,validAnswer] at e
  | some s =>
    by_cases yes : Target a b f h s
    · simp [r,validAnswer,yes] at e
      exact ⟨s,by simp [result,r,validAnswer,yes],rfl,e,yes⟩
    · simp [r,validAnswer,yes] at e

/-- The SIS solver needs no challenge oracle as input. It samples both
    tables privately and returns at most one difference. -/
def solve (a : Matrix) (b : Relation) (f : Expand) (p : Reader) (h g : Oracle) :
    Option VectorSIS := do
  let s ← result a b f p h
  let t ← result a b f p (replay p s.input h g)
  if s.input = t.input ∧ polynomial s.c ≠ polynomial t.c then
    some (difference s t)
  else none

def solved (a : Matrix) (b : Relation) (f : Expand) (p : Reader) (h g : Oracle) : Nat :=
  match solve a b f p h g with
  | none => 0
  | some v => bit (Kernel a b v)

theorem extracts (a : Matrix) (b : Relation) (f : Expand) (p : Reader) :
    Extracts p (tag a b f p) (imageOf f) (solved a b f p) := by
  intro h g x e u neq
  obtain ⟨s,hs,_,sx,first⟩ := fromTag a b f p h x e
  obtain ⟨t,ht,_,tx,second⟩ := fromTag a b f p _ x u
  have same := sx.trans tx.symm
  have diff : polynomial s.c ≠ polynomial t.c := by
    rw [first.1,second.1,sx,tx,newReply]
    exact neq
  have kernel := subtract a b f _ _ s t first second same diff
  have ans : solve a b f p h g = some (difference s t) := by
    simp [solve,hs,sx,ht,tx,diff]
  simp [solved,ans,bit,kernel]

def wins (a : Matrix) (b : Relation) (f : Expand) (p : Reader) :=
  total tables.xs (won (tag a b f p))

def forks (a : Matrix) (b : Relation) (f : Expand) (p : Reader) :=
  double tables (solved a b f p)

def collisions (f : Expand) := pairsEqual seeds (imageOf f)

theorem fixedFork (a : Matrix) (b : Relation) (f : Expand) (p : Reader) (q : Nat)
    (budget : ∀ h, (reads h p).length ≤ q) (covers : Covers p) :
    (wins a b f p)^2 * (256^48)^2 ≤
      q * (forks a b f p * (256^48)^2 + q*tableCount^2*collisions f) := by
  apply forkBound tables seeds p (tag a b f p) (imageOf f) (solved a b f p)
    inputs q tablePositive budget _ (extracts a b f p)
  intro h x e
  obtain ⟨s,_,r,sx,_⟩ := fromTag a b f p h x e
  exact sx ▸ covers h s r

#print axioms extracts
#print axioms fixedFork

end
end LatticePost.Fork
