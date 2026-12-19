import KeyBlocks

/-! Relate the sign convention of the stored short fields to the
    centered witness, and check both parts of Power2Round. -/
namespace LatticePost.Reference.Key
open PointMass (Tuple)
open Seeded (Bytes)
open Stream (Byte)

abbrev Small (d : Layout) := Tuple d.n (2*d.eta+1)
abbrev Column (d : Layout) := Tuple d.m 8380417
abbrev Relation (d : Layout) := Small d → Column d

variable {d : Layout}

def stored (x : Small d) : Tuple d.n (2^d.w) := fun i =>
  ⟨2*d.eta - (x i).val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.range⟩

def extract (v : Tuple d.n (2^d.w)) : Small d := fun i =>
  ⟨2*d.eta - (v i).val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

theorem extractStored (x : Small d) : extract (stored x) = x := by
  funext i
  exact Fin.ext (by simp only [extract,stored]; omega)

theorem storedExtract (v : Tuple d.n (2^d.w)) :
    stored (extract (d := d) v) = v ↔ ∀ i, (v i).val ≤ 2*d.eta := by
  constructor
  · intro h i
    rw [← h]
    exact Nat.sub_le _ _
  · intro h
    funext i
    have hi := h i
    exact Fin.ext (by simp only [extract,stored]; omega)

theorem centered (v : Tuple d.n (2^d.w)) (h : ∀ i, (v i).val ≤ 2*d.eta) (i : Fin d.n) :
    ((extract (d := d) v i).val : Int) - d.eta = (d.eta : Int) - (v i).val := by
  have hi := h i
  simp only [extract]
  omega

abbrev Coeff := Fin 8380417

def top (x : Coeff) : Fin 1024 := ⟨(x.val+4095)/8192,by omega⟩
def bottom (x : Coeff) : Fin 8192 := ⟨4096+8192*(top x).val-x.val,by simp only [top]; omega⟩

def parts (x : Coeff) (hi : Fin 1024) (lo : Fin 8192) :=
  ((x.val+4095) >>> 13) = hi.val ∧
  (x.val : Int) - 8192*hi.val = 4096 - (lo.val : Int)

theorem partsIff (x : Coeff) (hi : Fin 1024) (lo : Fin 8192) :
    parts x hi lo ↔ hi = top x ∧ lo = bottom x := by
  simp only [parts,Nat.shiftRight_eq_div_pow,Nat.reducePow,Fin.ext_iff,bottom,top]
  omega

theorem lowRange (x : Coeff) :
    -4095 ≤ (x.val : Int) - 8192*(top x).val ∧
    (x.val : Int) - 8192*(top x).val ≤ 4096 := by
  simp only [top]
  omega

#print axioms storedExtract
#print axioms centered
#print axioms partsIff
#print axioms lowRange
end LatticePost.Reference.Key
