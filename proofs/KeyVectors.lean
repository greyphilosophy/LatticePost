import KeyCompare
import PolyCoefficients
import Import44
import Import65

/-! The first short vector enters the transform immediately. The second
    stays in coefficient order until its row has passed through the two
    rounding comparisons. -/
namespace LatticePost.Reference.CSource.Expansion
open Transform
open Polynomial (Words flat)
open ClassicalGame (Signed liftPoly)

structure Pending (l k : Nat) where
  first : Fin l → Words
  second : Fin k → Words

structure Stored (l k : Nat) where
  first : Fin l → Words
  second : Fin k → Words
  tail : Fin k → Words

variable {l k : Nat}

def split (l k : Nat) (f : Nat → Nat) (data : Fin ((l+k)*256) → Nat) : Pending l k :=
  ⟨fun c => Polynomial.forward fun j => f (data ⟨256*c.val+j.val,by omega⟩),
   fun r j => f (data ⟨l*256+256*r.val+j.val,by omega⟩)⟩

def rows (a : Fin k → Fin l → Poly) (p : Pending l k) : Fin k → Words :=
  fun r => Polynomial.dot (fun c => Polynomial.words (a r c)) p.first

def recompute (a : Fin k → Fin l → Poly) (p : Pending l k) : Fin (k*256) → Nat :=
  flat fun r j => combine (rows a p r j) (p.second r j)

def store (p : Pending l k) (low : Fin (k*256) → Fin 8192) : Stored l k :=
  ⟨p.first,fun r => Polynomial.forward (p.second r),
   fun r => Polynomial.forward fun j => storeLow (lowPart (low ⟨256*r.val+j.val,by omega⟩).val)⟩

def ready (s₁ : Fin l → Signed) (s₂ : Fin k → Signed) : Pending l k :=
  ⟨fun col => Polynomial.forward (Polynomial.words (liftPoly (s₁ col))),fun row => Polynomial.words (liftPoly (s₂ row))⟩

def expected (s₁ : Fin l → Signed) (s₂ t₀ : Fin k → Signed) : Stored l k :=
  ⟨fun col => Polynomial.forward (Polynomial.words (liftPoly (s₁ col))),fun row => Polynomial.forward (Polynomial.words (liftPoly (s₂ row))),
   fun row => Polynomial.forward (Polynomial.words (liftPoly (t₀ row)))⟩

theorem combineEq (x : F) (y : Int) :
    combine x.val (Transform.residue y).val =
    (Transform.residue (((x.val : Int) + y) % 8380417)).val := by
  have mod (z : Int) : Transform.residue (z % 8380417) = Transform.residue z := by
    simp only [Transform.residue,Int.emod_emod]
  have cast : Transform.residue x.val = x := Fin.ext (by simp only [Transform.residue]; omega)
  rw [combine,Polynomial.sumF,mod,ClassicalGame.residueAdd,cast]

theorem coordinate {α : Type} (t : Fin k → Index → α) (r : Fin k) (j : Index) :
    flat t ⟨256*r.val+j.val,by omega⟩ = t r j := by
  unfold flat
  dsimp only
  congr 1 <;> apply Fin.ext <;> dsimp only <;> omega

theorem storeEq (s₁ : Fin l → Signed) (s₂ t : Fin k → Signed)
    (low : Fin (k*256) → Fin 8192) (high : Fin (k*256) → Fin 1024)
    (range : ∀ r j, 0 ≤ t r j ∧ t r j < 8380417)
    (parts : ∀ i, Key.parts (Transform.residue (flat t i)) (high i) (low i)) :
    store (ready s₁ s₂) low =
    expected s₁ s₂ (fun r j => t r j - 8192*((t r j + 4095)/8192)) := by
  have h (r : Fin k) :
      (fun j : Index => storeLow (lowPart (low ⟨256*r.val+j.val,by omega⟩).val)) =
      Polynomial.words (liftPoly (fun j => t r j - 8192*((t r j + 4095)/8192))) := by
    funext j
    have e := parts ⟨256*r.val+j.val,by omega⟩
    rw [coordinate] at e
    exact lowEq _ _ _ (range r j) e
  simp only [store,ready,expected,h]

theorem short44 (t : Nat) : shortBad44 t = false ↔ t ≤ 2*Key.mode44.eta := by
  change decide (t > 4) = false ↔ t ≤ 4
  simp

theorem short65 (t : Nat) : shortBad65 t = false ↔ t ≤ 2*Key.mode65.eta := by
  change decide (t > 8) = false ↔ t ≤ 8
  simp

#print axioms combineEq
#print axioms storeEq
end LatticePost.Reference.CSource.Expansion
