import PolyTransform
import Machine65

/-! The C accumulators run left to right. The mathematical row sums in
    the earlier proofs use right-associated addition. -/
namespace LatticePost.Reference.CSource.Polynomial
open Transform
open ClassicalGame (Signed liftPoly)
open scoped Lean.Grind

def product (x y : Words) := inverse fun j => point (x j) (y j)

def dot {n : Nat} (x y : Fin n → Words) := inverse fun j =>
  (List.ofFn (id : Fin n → Fin n)).foldl (fun s c => accumulate s (x c j) (y c j)) 0

theorem productEq (x y : Poly) :
    product (words x) (words y) = words (NTT.pointwise x y) := by
  have h : (fun j => point (words x j) (words y j)) = words (fun j => x j * y j) := by
    funext j
    exact mulF (x j) (y j)
  rw [product,h,inverseEq]
  rfl

theorem sumEq {n : Nat} (x y : Fin n → F) (cs : List (Fin n)) (s : F) :
    cs.foldl (fun acc c => accumulate acc (x c).val (y c).val) s.val =
      (s + cs.foldr (fun c acc => x c * y c + acc) 0).val := by
  induction cs generalizing s with
  | nil =>
    rw [List.foldl_nil,List.foldr_nil,show s + 0 = s by grind -cutsat]
  | cons c cs ih =>
    rw [List.foldl_cons,accumulateEq,ih,List.foldr_cons]
    apply congrArg Fin.val
    grind -cutsat

theorem dotEq {n : Nat} (x y : Fin n → Poly) :
    dot (fun c => words (x c)) (fun c => words (y c)) =
      words (NTT.inv fun j => (PointMass.digits n).xs.foldr
        (fun c acc => x c j * y c j + acc) 0) := by
  rw [dot,← inverseEq]
  apply congrArg inverse
  funext j
  have h := sumEq (fun c => x c j) (fun c => y c j) (PointMass.digits n).xs 0
  rw [show ∀ z : F, 0 + z = z by intro z; grind -cutsat] at h
  exact h

def Reduced (y : Signed) := ∀ j, -8380417 ≤ y j ∧ y j < 2*8380417
def prepare (y : Signed) : Words := forward fun j => liftMask (y j)

theorem prepareEq (y : Signed) (h : Reduced y) :
    prepare y = words (NTT.ntt (liftPoly y)) := by
  rw [prepare,← forwardEq]
  apply congrArg forward
  funext j
  have e := (CSource.reduceEq _ (h j).1 (h j).2).2.2
  simp only [words,liftPoly,Transform.residue,liftMask]
  omega

theorem centeredEq (x : F) : center x.val = Sign44.Machine.centered x := by
  rw [(CSource.centerEq x.val x.isLt).1]
  unfold PointMass.center Sign44.Machine.centered
  split <;> omega

/-- The challenge is supplied in coefficient order. The stored key
    polynomial is the transformed canonical lift of the signed input. -/
def multiply (s : Signed) (c : Poly) : Words :=
  product (forward (words (liftPoly s))) (forward (words c))

theorem multiplyEq (s : Signed) (c : Poly) :
    multiply s c = words (NTT.pointwise (NTT.ntt (liftPoly s)) (NTT.ntt c)) := by
  rw [multiply,forwardEq,forwardEq,productEq]

theorem centeredProduct (s : Signed) (c : Poly) (j : Index) :
    center (multiply s c j) = Sign44.Machine.mul c s j := by
  rw [multiplyEq,words,centeredEq]
  rfl

theorem centeredRange (s : Signed) (c : Poly) (j : Index) :
    -4190208 ≤ Sign44.Machine.mul c s j ∧ Sign44.Machine.mul c s j ≤ 4190208 := by
  rw [← centeredProduct,multiplyEq,words]
  exact (CSource.centerEq _ (Fin.isLt _)).2

#print axioms productEq
#print axioms dotEq
#print axioms centeredProduct
end LatticePost.Reference.CSource.Polynomial
