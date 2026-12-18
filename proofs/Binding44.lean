import Byte44

/-! Binding of a classical submission to one verification point.
    A repeated point must also use its most recently written seed.
    Only this local statement is needed, even with repeated writes. -/
namespace LatticePost.Sign44
open PointMass
open Transform (Index injective transformSub forwardInverse)
noncomputable section

theorem hintDistance (x : Int) (b : Bool) :
    -190465 ≤ center (190464 * useHint b x - x) ∧
      center (190464 * useHint b x - x) ≤ 190465 := by
  have hh : high x = (x % 8380417 + 95231) / 190464 ∨
      high x = (x % 8380417 + 95231) / 190464 - 44 := by
    unfold high; omega
  have h0 : 0 ≤ high x ∧ high x ≤ 43 := by unfold high; omega
  have up : (high x + 1) % 44 = high x + 1 ∨ (high x + 1) % 44 = 0 := by omega
  have dn : (high x - 1) % 44 = high x - 1 ∨ (high x - 1) % 44 = 43 := by omega
  unfold center useHint
  split
  · split
    · rename_i pos
      simp only [lowPart] at pos
      split at pos <;> rcases hh with hh|hh <;> rcases up with hu|hu <;> omega
    · rename_i neg
      simp only [lowPart] at neg
      split at neg <;> rcases hh with hh|hh <;> rcases dn with hd|hd <;> omega
  · rcases hh with hh|hh <;> omega

def diff (x y : Vector) : Vector := fun i => x i - y i

/-- A systematic Module-SIS relation written with its least centered
    completion. The judge has only the expanded matrix and the vector. -/
def shortRelation (a : Matrix) (z : Vector) : Prop :=
  z ≠ (fun _ => 0) ∧ (∀ k, -261986 ≤ z k ∧ z k ≤ 261986) ∧
    ∀ r i, -380930 ≤ center (mat a z r i) ∧ center (mat a z r i) ≤ 380930

private theorem matDiff (a : Matrix) (x y : Vector) (r : Row) (i : Index) :
    mat a (diff x y) r i % 8380417 = (mat a x r i - mat a y r i) % 8380417 := by
  have eq : coeffs a r (reduce (diff x y)) =
      fun j => coeffs a r (reduce x) j - coeffs a r (reduce y) j := by
    apply injective
    funext j
    unfold coeffs
    rw [transformSub,forwardInverse,forwardInverse,forwardInverse]
    refine congrFun (dotSub a r _ _ _ ?_) j
    intro c
    funext k
    apply Fin.ext
    simp only [reducedPoly,ClassicalGame.liftPoly,unpack,diff,ClassicalGame.residueSub]
  have h := congrArg Fin.val (congrFun eq i)
  simp only [Fin.sub_def] at h
  unfold mat
  omega

private theorem hintUnique (x : Int) (b c : Bool) (eq : useHint b x = useHint c x) : b = c := by
  cases b <;> cases c <;> simp [useHint] at * <;> split at eq <;> omega

private theorem close (x y d : Int) (b c : Bool)
    (same : useHint b x = useHint c y) (eq : d % 8380417 = (x-y) % 8380417) :
    -380930 ≤ center d ∧ center d ≤ 380930 := by
  have u := hintDistance x b
  have v := hintDistance y c
  rw [same] at u
  unfold center at *
  omega


theorem readDigit44 (x : Image) (h : Hint) (j : Fin 1024) :
    ((corrected x h j).val : Int) = useHint (h j) (x j) := by
  simp only [corrected]
  apply Int.toNat_of_nonneg
  unfold useHint high
  split <;> first | omega | split <;> omega

theorem binding (a : Matrix) (p : Public) (c : Challenge) (s t : Signature)
    (one : allowed s) (two : allowed t) (ne : s ≠ t) (seed : s.1 = t.1)
    (same : publicPoint a p c s = publicPoint a p c t) :
    shortRelation a (diff s.2.1 t.2.1) := by
  let v := fun z => residual a (upper p) z c
  have eq (j : Fin 1024) : useHint (s.2.2 j) (flatten (v s.2.1) j) =
      useHint (t.2.2 j) (flatten (v t.2.1) j) := by
    unfold publicPoint at same
    rw [← readDigit44,← readDigit44]
    exact congrArg (fun b : Digits => ((b j).val : Int)) same
  refine ⟨?_,?_,?_⟩
  · intro zero
    have sz : s.2.1 = t.2.1 := by
      funext k
      have h := congrFun zero k
      unfold diff at h
      omega
    have hh : s.2.2 = t.2.2 := by
      funext j
      have h := eq j
      rw [sz] at h
      exact hintUnique _ _ _ h
    exact ne (Prod.ext seed (Prod.ext sz hh))
  · intro k
    have h := one.1 k
    have hh := two.1 k
    unfold diff
    omega
  · intro r i
    have h := eq (output r i)
    have back (x : Full) : flatten x (output r i) = x r i := by
      have ei : (output r i).val / 256 = r.val := by simp only [output]; omega
      have ej : (output r i).val % 256 = i.val := by simp only [output]; omega
      unfold flatten
      rw [show (⟨(output r i).val / 256,by omega⟩ : Row) = r from Fin.ext ei,
        show (⟨(output r i).val % 256,by omega⟩ : Index) = i from Fin.ext ej]
    rw [back,back] at h
    apply close _ _ _ _ _ h
    rw [matDiff]
    unfold v residual
    omega

/-- The completion is deterministic. Both vectors are bounded by
    max (2*(131072-78)) (4*95232+2) = 380930. -/
def complete (a : Matrix) (z : Vector) : Full := fun r i => -center (mat a z r i)

theorem systematic (a : Matrix) (z : Vector) (h : shortRelation a z) :
    z ≠ (fun _ => 0) ∧ (∀ j, -380930 ≤ z j ∧ z j ≤ 380930) ∧
    ∀ r i, -380930 ≤ complete a z r i ∧ complete a z r i ≤ 380930 ∧
      (complete a z r i + mat a z r i) % 8380417 = 0 := by
  refine ⟨h.1,fun j => ?_,fun r i => ?_⟩
  · have := h.2.1 j; omega
  · have := h.2.2 r i
    unfold complete center at *
    omega

#print axioms hintDistance
#print axioms binding
#print axioms systematic
end
end LatticePost.Sign44
