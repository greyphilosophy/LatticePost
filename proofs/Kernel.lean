import Theorem3
import Collisions

/-! Subtract two self-target answers at the same input. Compare actual
    challenge polynomials, since distinct term lists can give the same sum. -/
namespace LatticePost.Fork
open ClassicalGame PointMass ClassicalStep
open Classical
noncomputable section
open Transform Bounds Forgery
set_option exponentiation.threshold 30000

open scoped Lean.Grind

def polynomial (c : Challenge) := action unitPoly c.val
def imageOf (f : Expand) (v : Seeds) := polynomial (f v)

private theorem evalZeros (n : Nat) (t : F) :
    eval (List.ofFn (fun _ : Fin n => (0 : F))) t = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ,eval,ih]; grind -cutsat

theorem unitSpectrum (j : Index) : spectrum unitPoly j = 1 := by
  have e : List.ofFn (liftPoly unitPoly) =
      (1 : F) :: List.ofFn (fun _ : Fin 255 => (0 : F)) := by
    rw [List.ofFn_succ]
    have tail : (fun i : Fin 255 => liftPoly unitPoly i.succ) = fun _ => (0 : F) := by
      funext i
      simp only [liftPoly,unitPoly,Fin.val_succ,Nat.succ_ne_zero,if_false]
      rfl
    rw [tail]
    rfl
  unfold spectrum transform
  rw [e,eval,evalZeros]
  grind -cutsat

theorem polySpec (c : Challenge) (j : Index) :
    spectrum (polynomial c) j = factor j c.val := by
  rw [polynomial,actionSpec,unitSpectrum]
  grind -cutsat

structure VectorSIS where
  u : Full
  z : Vector
  c : Signed

/-- The systematic kernel equation in all 256 transform coordinates.
    The last component alone suffices to certify nonzero modulo q. -/
def Kernel (a : Matrix) (b : Relation) (s : VectorSIS) : Prop :=
  (∀ r, Bounded (s.u r) 1448962) ∧
  (∀ i, -1448962 ≤ s.z i ∧ s.z i ≤ 1448962) ∧ Bounded s.c 1448962 ∧
  (∃ i, residue (s.c i) ≠ 0) ∧
  ∀ r j, spectrum (s.u r) j + dot a r (reduce s.z) j +
    spectrum s.c j * spectrum (Recovery.full b r) j = 0

def difference (s t : Answer) : VectorSIS where
  u r i := s.u r i - t.u r i
  z i := s.z i - t.z i
  c i := polynomial s.c i - polynomial t.c i

def rhs (x : Input) (r : Row) : Signed :=
  fun i => 523776 * ((x.2 (output r i)).val : Int)

theorem spectral (a : Matrix) (b : Relation) (f : Expand) (h : Oracle)
    (s : Answer) (ok : Target a b f h s) (r : Row) (j : Index) :
    spectrum (s.u r) j + dot a r (reduce s.z) j +
      spectrum (polynomial s.c) j * spectrum (Recovery.full b r) j =
        spectrum (rhs s.input r) j := by
  have e : liftPoly (fun i => s.u r i + mat a s.z r i +
      action (Recovery.full b r) s.c.val i) = liftPoly (rhs s.input r) := by
    funext i
    apply Fin.ext
    simp only [liftPoly,residue,rhs]
    exact congrArg Int.toNat (ok.2.2 r i)
  have spec := congrArg (fun y => transform y j) e
  change spectrum (fun i => s.u r i + mat a s.z r i +
    action (Recovery.full b r) s.c.val i) j = _ at spec
  rw [addSpec,addSpec,matSpec,actionSpec] at spec
  rw [polySpec]
  exact spec

theorem subtract (a : Matrix) (b : Relation) (f : Expand) (h g : Oracle)
    (s t : Answer) (first : Target a b f h s) (second : Target a b f g t)
    (same : s.input = t.input) (diff : polynomial s.c ≠ polynomial t.c) :
    Kernel a b (difference s t) := by
  obtain ⟨su,sz,sc⟩ := first.2.1
  obtain ⟨tu,tz,tc⟩ := second.2.1
  refine ⟨fun r i => differenceBound _ _ (su r i) (tu r i),
    fun i => differenceBound _ _ (sz i) (tz i),
    fun i => differenceBound _ _ (sc i) (tc i),?_,?_⟩
  · apply Classical.byContradiction
    intro zero
    apply diff
    funext i
    have e : residue (polynomial s.c i - polynomial t.c i) = 0 :=
      Classical.byContradiction (fun ne => zero ⟨i,ne⟩)
    have u : -724481 ≤ polynomial s.c i ∧ polynomial s.c i ≤ 724481 := sc i
    have v : -724481 ≤ polynomial t.c i ∧ polynomial t.c i ≤ 724481 := tc i
    have val := congrArg Fin.val e
    simp only [residue,Fin.val_zero] at val
    omega
  · intro r j
    have sub (col : Column) :
        maskPoly (reduce (difference s t).z) col = fun i =>
          maskPoly (reduce s.z) col i - maskPoly (reduce t.z) col i := by
      simp only [reducedPoly]
      funext i
      exact residueSub _ _
    have se := spectral a b f h s first r j
    have te := spectral a b f g t second r j
    rw [same] at se
    rw [dotSub a r _ _ _ sub]
    simp only [difference,subSpec]
    grind -cutsat

#print axioms unitSpectrum
#print axioms spectral
#print axioms subtract

end
end LatticePost.Fork
