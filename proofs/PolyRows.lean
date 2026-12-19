import PolyProducts
import HintRecovery

/-! From the sampled offsets to the matrix rows used for both the
    commitment and the residual. No assumption on the challenge is needed. -/
namespace LatticePost.Reference.CSource.Polynomial
open Transform
open Recovery (Mode span)
open ClassicalGame (Signed liftPoly)

def bounded {n : Nat} (y : Fin n → Int) :=
  ∀ j, -8380417 ≤ y j ∧ y j < 8380417

theorem widths : ∀ i : Wire.ProfileId,
    (1 ≤ Codec44.width i ∧ Codec44.width i ≤ 130993) ∧
    (1 ≤ Wide.width i ∧ Wide.width i ≤ 524091) := by decide +kernel

def draw44 {w : Nat} (lo : Sign44.Vector) (x : Sign44.Mask (w+156)) : Sign44.Vector :=
  fun j => mask44 (lo j) (x j).val

def draw65 {w : Nat} (lo : ClassicalGame.Vector) (x : PointMass.Mask (w+392)) :
    ClassicalGame.Vector := fun j => mask65 (lo j) (x j).val

theorem bound44 (i : Wire.ProfileId) (msg : Seeded.Bytes (Codec44.capacity i))
    (x : Sign44.Mask (Sign44.source i)) : bounded (draw44 (Sign44.lower i msg) x) := by
  intro j
  have h := Reference.lowerBound i msg j
  have s : (x j).val < Codec44.width i + 156 := (x j).isLt
  have t := (widths i).1
  unfold draw44 mask44
  rw [show Int.ofNat (x j).val = ((x j).val : Int) from rfl]
  omega

theorem bound65 (p : Wire.Payload) (x : PointMass.Mask (Wide.source p.idx)) :
    bounded (draw65 (Reference.Mode65.lower p) x) := by
  intro j
  have h := Reference.Mode65.lowerBound p j
  have s : (x j).val < Wide.width p.idx + 392 := (x j).isLt
  have t := (widths p.idx).2
  unfold draw65 mask65
  rw [show Int.ofNat (x j).val = ((x j).val : Int) from rfl]
  omega

def row44 (a : Sign44.Matrix) (y : Sign44.Vector) (r : Sign44.Row) :=
  dot (fun c => words (fun j => a (Sign44.entry r c j))) (fun c => prepare (Sign44.unpack y c))

def row65 (a : PointMass.Matrix) (y : ClassicalGame.Vector) (r : Row) :=
  dot (fun c => words (fun j => a (entry r c j))) (fun c => prepare (ClassicalGame.unpack y c))

theorem terms (f : Sign44.Column → F) (cs : List Sign44.Column) :
    cs.foldr (fun c acc => f c + acc) 0 = Sign44.addTerms f cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.foldr_cons,ih,Sign44.addTerms]

theorem row44Eq (a : Sign44.Matrix) (y : Sign44.Vector) (r : Sign44.Row) (h : bounded y) :
    row44 a y r = words (Sign44.Machine.rowProduct a y r) := by
  have lift (c : Sign44.Column) : Reduced (Sign44.unpack y c) := by
    intro j
    have := h (Sign44.maskIndex c j)
    unfold Sign44.unpack
    omega
  unfold row44 Sign44.Machine.rowProduct
  simp only [fun c => prepareEq _ (lift c)]
  rw [dotEq]
  simp only [← terms]

theorem row65Eq (a : PointMass.Matrix) (y : ClassicalGame.Vector) (r : Row) (h : bounded y) :
    row65 a y r = words (Reference.Mode65.rowProduct a y r) := by
  have lift (c : Column) : Reduced (ClassicalGame.unpack y c) := by
    intro j
    have := h (maskIndex c j)
    unfold ClassicalGame.unpack
    omega
  unfold row65 Reference.Mode65.rowProduct
  simp only [fun c => prepareEq _ (lift c)]
  rw [dotEq]

#print axioms row44Eq
#print axioms row65Eq
end LatticePost.Reference.CSource.Polynomial
