import PolyRows

/-! The response, raw residual and adjustment arrays of one completed
    polynomial calculation. The types allow independent matrix and key
    inputs. The finishing contract follows without a key relation. -/
namespace LatticePost.Reference.CSource.Polynomial
open Transform
open ClassicalGame (Signed)

def flat {n : Nat} {α : Type} (x : Fin n → Index → α) (i : Fin (n*256)) :=
  x ⟨i.val / 256,by omega⟩ ⟨i.val % 256,by omega⟩

theorem flatIndex {n : Nat} {α : Type} (x : Fin n → Index → α) (hn : n ≤ 6)
    (c : Fin n) (j : Index) :
    ∃ h : index c.val j.val < n*256, flat x ⟨index c.val j.val,h⟩ = x c j := by
  rw [(indexEq (show c.val < 6 by omega) j.isLt).1]
  refine ⟨by omega,?_⟩
  unfold flat
  dsimp only
  congr 1 <;> apply Fin.ext <;> dsimp only <;> omega

structure Coefficients (l k : Nat) where
  z : Fin (l*256) → Int
  r : Fin (k*256) → Int
  v : Fin (k*256) → Int

variable {l k : Nat}

def assemble (y : Fin (l*256) → Int) (w : Fin k → Words)
    (s₁ : Fin l → Signed) (s₂ t₀ : Fin k → Signed) (c : Poly) : Coefficients l k :=
  ⟨fun i => response (y i) (flat (fun col => multiply (s₁ col) c) i),
   flat (fun row j => residual (w row j) (multiply (s₂ row) c j)),
   flat (fun row j => adjustment (multiply (t₀ row) c j))⟩

def values (y : Fin (l*256) → Int) (w : Fin k → Poly)
    (s₁ : Fin l → Signed) (s₂ t₀ : Fin k → Signed) (c : Poly) : Coefficients l k :=
  ⟨fun i => y i + flat (fun col => Sign44.Machine.mul c (s₁ col)) i,
   flat (fun row j => ((w row j).val : Int) - Sign44.Machine.mul c (s₂ row) j),
   flat (fun row => Sign44.Machine.mul c (t₀ row))⟩

theorem assembleEq (y : Fin (l*256) → Int) (w : Fin k → Poly)
    (s₁ : Fin l → Signed) (s₂ t₀ : Fin k → Signed) (c : Poly) :
    assemble y (fun r => words (w r)) s₁ s₂ t₀ c = values y w s₁ s₂ t₀ c := by
  simp only [assemble,values,flat,response,residual,adjustment,centeredProduct,words]
  rfl

structure Bounds (a : Coefficients l k) : Prop where
  raw : ∀ i, -2*8380417 ≤ a.z i ∧ a.z i ≤ 2*8380417
  residual : ∀ i, admissible (a.r i) (a.v i)

theorem ranges (y : Fin (l*256) → Int) (w : Fin k → Poly)
    (s₁ : Fin l → Signed) (s₂ t₀ : Fin k → Signed) (c : Poly) (h : bounded y) :
    Bounds (values y w s₁ s₂ t₀ c) := by
  constructor
  · intro i
    have small := h i
    have prod := centeredRange (s₁ ⟨i.val/256,by omega⟩) c ⟨i.val%256,by omega⟩
    dsimp only [values,flat]
    omega
  · intro i
    let row : Fin k := ⟨i.val/256,by omega⟩
    let j : Index := ⟨i.val%256,by omega⟩
    have second := centeredRange (s₂ row) c j
    have tail := centeredRange (t₀ row) c j
    have canonical := (w row j).isLt
    dsimp only [values,flat,admissible]
    dsimp only [row,j] at second tail canonical
    omega

def coefficients44 (a : Sign44.Matrix) (sk : Sign44.Secrets) (t : Sign44.Full)
    (y : Sign44.Vector) (c : Poly) : Coefficients 4 4 :=
  assemble y (row44 a y) sk.s1 sk.s2 (Sign44.t0 t) c

def coefficients65 (a : PointMass.Matrix) (sk : ClassicalGame.Secrets) (t : ClassicalGame.Full)
    (y : ClassicalGame.Vector) (c : Poly) : Coefficients 5 6 :=
  assemble y (row65 a y) sk.s1 sk.s2 (ClassicalGame.t0 t) c

theorem coefficients44Eq (a : Sign44.Matrix) (sk : Sign44.Secrets) (t : Sign44.Full)
    (y : Sign44.Vector) (c : Poly) (h : bounded y) :
    coefficients44 a sk t y c =
    values y (Sign44.Machine.rowProduct a y) sk.s1 sk.s2 (Sign44.t0 t) c := by
  rw [coefficients44,funext (fun r => row44Eq a y r h),assembleEq]

theorem coefficients65Eq (a : PointMass.Matrix) (sk : ClassicalGame.Secrets) (t : ClassicalGame.Full)
    (y : ClassicalGame.Vector) (c : Poly) (h : bounded y) :
    coefficients65 a sk t y c =
    values y (Reference.Mode65.rowProduct a y) sk.s1 sk.s2 (ClassicalGame.t0 t) c := by
  rw [coefficients65,funext (fun r => row65Eq a y r h),assembleEq]

#print axioms flatIndex
#print axioms ranges
#print axioms coefficients44Eq
#print axioms coefficients65Eq
end LatticePost.Reference.CSource.Polynomial
