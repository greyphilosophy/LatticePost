import PolySource
import ScalarField
import InverseNTT

/-! The extracted 32-bit operations agree with arithmetic in the transform field. -/
namespace LatticePost.Reference.CSource.Polynomial
open CValue Transform

theorem mulF (x y : F) : mul x.val y.val = (x*y).val :=
  (CSource.mulEq _ _ x.isLt y.isLt).2

theorem sumF (x y : F) : subtract_q (add32 x.val y.val) = (x+y).val := by
  rw [conditionalSub _ (by unfold add32; omega), Fin.val_add]
  unfold add32
  split <;> omega

theorem diffF (x y : F) :
    subtract_q (sub32 (add32 x.val 8380417) y.val) = (x-y).val := by
  rw [conditionalSub _ (by unfold sub32 add32; omega), Fin.sub_def]
  unfold sub32 add32
  dsimp only
  split <;> omega

theorem negF (x : F) (nz : x ≠ 0) : sub32 8380417 x.val = (-x).val := by
  rw [Fin.val_neg,if_neg nz]
  unfold sub32
  omega

theorem forwardPairEq (t x y : F) :
    forwardPair t.val x.val y.val = ((x + y*t).val,(x - y*t).val) := by
  simp only [forwardPair,mulF,sumF,diffF]

theorem inversePairEq (t x y : F) (nz : t ≠ 0) :
    inversePair t.val x.val y.val = ((x+y).val,((x-y)*(-t)).val) := by
  simp only [inversePair,sumF,diffF,negF t nz,mulF]

theorem scaleEq (x : F) : scale x.val = (x * 8347681).val :=
  mulF x 8347681

theorem accumulateEq (s x y : F) : accumulate s.val x.val y.val = (s + x*y).val := by
  rw [accumulate,mulF,sumF]

theorem indexEq {i j : Nat} (hi : i < 6) (hj : j < 256) :
    index i j = 256*i + j ∧ index i j < 1536 := by
  unfold index add32 mul32
  omega

#print axioms forwardPairEq
#print axioms inversePairEq
#print axioms accumulateEq
end LatticePost.Reference.CSource.Polynomial
