import ForwardNTT
import Attempt44

/-! The inverse traverses the same stages in reverse order. Every pair of
    butterflies contributes a factor two. After the eight stages the
    multiplication by 8347681 restores the original input. -/
namespace LatticePost.Reference.NTT
open Transform
open scoped Lean.Grind

theorem cancelStage {w : Nat} (good : w ∈ stages) (p q : Buffer) (a : F)
    (h : ∀ i : Index, q i.val = a * forward w p i.val) (j : Index) :
    backward w q j.val = (a*2) * p j.val := by
  obtain ⟨d,eq⟩ := valid good
  have shape : layout w j.val := eq ▸ stageShape d j
  unfold layout at shape
  dsimp only at shape
  obtain ⟨lt,atj,ll,lr,plus,minus,inv⟩ := shape
  have l := h ⟨left w j.val,by omega⟩
  have r := h ⟨left w j.val + w,lt⟩
  dsimp only [forward] at l r
  rw [ll,plus] at l
  rw [lr,minus] at r
  dsimp only [backward]
  rw [l,r]
  split
  · rename_i high
    rw [if_pos high] at atj
    grind -cutsat
  · rename_i low
    rw [if_neg low] at atj
    grind -cutsat

def undo : List Nat → Buffer → Buffer
  | [], p => p
  | w::ws, p => backward w (undo ws p)

theorem cancelChain (ws : List Nat) (good : ∀ w ∈ ws, w ∈ stages) (p q : Buffer)
    (h : ∀ i : Index, q i.val = run ws p i.val) (j : Index) :
    undo ws q j.val = (2 : F)^ws.length * p j.val := by
  induction ws generalizing p j with
  | nil =>
    rw [undo,h,run,List.length_nil,show (2 : F)^0 = 1 by rfl]
    grind -cutsat
  | cons w ws ih =>
    have ok : w ∈ stages := good _ (by simp)
    have tail : ∀ v ∈ ws, v ∈ stages := fun v hv => good v (by simp [hv])
    rw [undo,List.length_cons,show (2 : F)^(ws.length+1) = (2 : F)^ws.length*2 by rfl]
    exact cancelStage ok p (undo ws q) _ (ih tail (forward w p) h) j

def inv (x : Poly) : Poly := fun j => undo stages (buffer x) j.val * 8347681

theorem read (x : Poly) (j : Index) : buffer x j.val = x j := by
  apply congrArg x
  exact Fin.ext (by simp [Fin.ofNat,Nat.mod_eq_of_lt j.isLt])

theorem undoNTT (p : Poly) : inv (ntt p) = p := by
  funext j
  have h (i : Index) : buffer (ntt p) i.val = run stages (buffer p) i.val := read (ntt p) i
  have normal : (2 : F)^stages.length * 8347681 = 1 := by decide +kernel
  rw [inv,cancelChain stages (fun _ e => e) (buffer p) _ h j,read]
  have reorder (a b c : F) : a*b*c = a*c*b := by grind -cutsat
  rw [reorder,normal]
  grind -cutsat

theorem inverseEq (x : Poly) : inv x = inverse x := by
  have h := undoNTT (inverse x)
  rw [forwardEq,forwardInverse] at h
  exact h

def pointwise (x y : Poly) := inv (fun i => x i * y i)

theorem product (x : ClassicalGame.Signed) (terms : List ClassicalGame.Term) :
    pointwise (ntt (ClassicalGame.liftPoly x)) (fun i => ClassicalGame.factor i terms) =
    ClassicalGame.liftPoly (ClassicalGame.action x terms) := by
  apply Transform.injective
  funext j
  unfold pointwise
  rw [inverseEq,forwardInverse,forwardEq]
  change ClassicalGame.spectrum x j * _ = ClassicalGame.spectrum (ClassicalGame.action x terms) j
  rw [ClassicalGame.actionSpec]
  grind -cutsat

theorem dot44 (a : Sign44.Matrix) (y : Sign44.Vector) (r : Sign44.Row) :
    inv (Sign44.dot a r (Sign44.reduce y)) = ClassicalGame.liftPoly (Sign44.mat a y r) := by
  apply Transform.injective
  rw [inverseEq,forwardInverse]
  exact (Sign44.matSpec a y r).symm

theorem dot65 (a : PointMass.Matrix) (y : ClassicalGame.Vector) (r : Transform.Row) :
    inv (Transform.dot a r (ClassicalGame.reduce y)) =
    ClassicalGame.liftPoly (ClassicalGame.mat a y r) := by
  apply Transform.injective
  rw [inverseEq,forwardInverse]
  exact (ClassicalGame.matSpec a y r).symm

#print axioms cancelStage
#print axioms inverseEq
#print axioms product
#print axioms dot44
#print axioms dot65
end LatticePost.Reference.NTT
