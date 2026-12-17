import HonestVerification

/-! Binding for a fixed public verification point. The two signatures
    have the same entire challenge seed. Only a nonzero short relation in
    the public matrix can give another opening of the same frame. -/
namespace LatticePost.Strong
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast

abbrev Response := ClassicalGame.Vector
def diff (x y : Response) : Response := fun i => x i - y i

/-- A systematic Module-SIS relation written with its least centered
    completion. The judge has only the expanded matrix and the vector. -/
def short (a : Matrix) (z : Response) : Prop :=
  z ≠ (fun _ => 0) ∧ (∀ k, -524090 ≤ z k ∧ z k ≤ 524090) ∧
    ∀ r i, -1047554 ≤ center (mat a z r i) ∧ center (mat a z r i) ≤ 1047554

private theorem matDiff (a : Matrix) (x y : Response) (r : Row) (i : Index) :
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
    simp only [maskPoly,reduce,diff,residueSub,Fin.sub_def]
    omega
  have h := congrArg Fin.val (congrFun eq i)
  simp only [Fin.sub_def] at h
  unfold mat
  omega

private theorem hintUnique (x : Int) (b c : Bool) (eq : useHint b x = useHint c x) : b = c := by
  cases b <;> cases c <;> simp [useHint] at * <;> split at eq <;> omega

private theorem digitsUnique (v : Full) (b c : Hint)
    (eq : Forgery.highDigits v b = Forgery.highDigits v c) : b = c := by
  funext j
  let r : Row := ⟨j.val / 256,by omega⟩
  let i : Index := ⟨j.val % 256,by omega⟩
  have idx : j = output r i := Fin.ext (Nat.div_add_mod _ _).symm
  rw [idx]
  apply hintUnique (v r i)
  rw [← Forgery.readDigit,← Forgery.readDigit,eq]

private theorem close (x y d : Int) (b c : Bool)
    (same : useHint b x = useHint c y) (eq : d % 8380417 = (x-y) % 8380417) :
    -1047554 ≤ center d ∧ center d ≤ 1047554 := by
  have u := hintDistance x b
  have v := hintDistance y c
  rw [same] at u
  unfold center at *
  omega

theorem binding (a : Matrix) (p : Ordinary.Public) (f : Expand) (m : Frame)
    (s t : Signature) (one : inBox (Wide.width m.idx) (lo m) s.2.1)
    (two : inBox (Wide.width m.idx) (lo m) t.2.1) (ne : s ≠ t)
    (seed : s.1 = t.1) (same : commitment a p f s = commitment a p f t) :
    short a (diff s.2.1 t.2.1) := by
  let v (z : Response) : Full :=
    fun r i => mat a z r i - action (Ordinary.highTerm p r) (f t.1).val i
  simp only [commitment,Ordinary.checkPoint,seed] at same
  change Forgery.highDigits (v s.2.1) s.2.2 = Forgery.highDigits (v t.2.1) t.2.2 at same
  refine ⟨?_,?_,?_⟩
  · intro zero
    have sz : s.2.1 = t.2.1 := by
      funext k
      have h := congrFun zero k
      unfold diff at h
      omega
    rw [sz] at same
    exact ne (Prod.ext seed (Prod.ext sz (digitsUnique _ _ _ same)))
  · intro k
    have le : Wide.width m.idx ≤ 524091 := by
      unfold Wide.width
      exact Nat.div_le_self _ _
    have h := one k
    have h' := two k
    unfold diff
    omega
  · intro r i
    refine close (v s.2.1 r i) (v t.2.1 r i) _ (s.2.2 (output r i)) (t.2.2 (output r i)) ?_ ?_
    · rw [← Forgery.readDigit,← Forgery.readDigit,same]
    · rw [matDiff]
      unfold v
      omega

#print axioms matDiff
#print axioms digitsUnique
#print axioms binding
end
end LatticePost.Strong
