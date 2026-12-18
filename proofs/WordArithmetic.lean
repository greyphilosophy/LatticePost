import Mask44

/-! Mathematical semantics of the reciprocal and cutoff in reference/latticepost.c.
    Products are widened exactly as in the reference. The range statements
    specify which intermediates can be narrowed without changing their value. -/
namespace LatticePost.Reference
open PointMass

def guess (base x s : Nat) := x * (base / s) / base

theorem estimate {base x s : Nat} (word : x < base) (pos : 0 < s) :
    guess base x s * s ≤ x ∧ x < (guess base x s + 2) * s := by
  have hb : 0 < base := by omega
  let g := guess base x s
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hb
    calc
      base * (g * s) = base * g * s := (Nat.mul_assoc ..).symm
      _ ≤ x * (base / s) * s := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
      _ ≤ x * base := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
      _ = base * x := Nat.mul_comm ..
  · have a : x * (base / s) < (g + 1) * base :=
      (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
    have tail : x * (base % s) < base * s :=
      Nat.mul_lt_mul_of_lt_of_le word (Nat.le_of_lt (Nat.mod_lt _ pos)) pos
    apply Nat.lt_of_mul_lt_mul_right (a := base)
    calc
      x * base = x * (base / s) * s + x * (base % s) := by
        rw [Nat.mul_assoc, ← Nat.mul_add, Nat.mul_comm (base / s), Nat.div_add_mod]
      _ < (g + 1) * base * s + base * s :=
        Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right a pos) tail
      _ = (g + 2) * s * base := by
        rw [← Nat.add_mul, ← Nat.succ_mul, Nat.mul_right_comm]

def residue (base x s : Nat) :=
  let rem := x - guess base x s * s
  if rem ≥ s then rem - s else rem

theorem exactResidue {base x s : Nat} (word : x < base) (pos : 0 < s) :
    residue base x s = x % s := by
  obtain ⟨lo,hi⟩ := estimate word pos
  rw [Nat.add_mul] at hi
  let rem := x - guess base x s * s
  have hr : rem < 2*s := by unfold rem; omega
  have rewrite : x % s = rem % s := by
    calc
      x % s = (s * guess base x s + rem) % s := by
        rw [Nat.mul_comm s]; unfold rem; rw [Nat.add_sub_of_le lo]
      _ = rem % s := Nat.mul_add_mod ..
  rw [rewrite]
  change (if rem ≥ s then rem - s else rem) = _
  split
  · rename_i h
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : rem-s < s)]
  · exact (Nat.mod_eq_of_lt (by omega)).symm

abbrev base32 := 2^32

theorem fitsWords (x : Fin base32) {s : Nat} (hs : 1 < s) :
    base32/s < base32 ∧ x.val * (base32/s) < 2^64 ∧
    base32/s*s ≤ base32 ∧ guess base32 x.val s < base32 ∧
    guess base32 x.val s * s ≤ x.val ∧ x.val - guess base32 x.val s * s < base32 := by
  have inv := Nat.div_lt_self (by decide : 0 < base32) hs
  have wide : x.val * (base32/s) < base32*base32 :=
    Nat.mul_lt_mul_of_lt_of_le x.isLt (Nat.le_of_lt inv) (by decide)
  exact ⟨inv,wide,Nat.div_mul_le_self ..,(Nat.div_lt_iff_lt_mul (by decide : 0 < base32)).mpr wide,
    (estimate x.isLt (by omega : 0 < s)).1, Nat.lt_of_le_of_lt (Nat.sub_le ..) x.isLt⟩

def readWord (s : Nat) (x : Fin base32) : Option Nat :=
  if x.val < base32/s*s then some (residue base32 x.val s) else none

theorem readEq {s : Nat} (pos : 0 < s) (x : Fin base32) :
    readWord s x = ((Stream.residueCodec base32 s pos).read x).map Fin.val := by
  simp only [readWord, Stream.residueCodec, Nat.div_lt_iff_lt_mul pos, exactResidue x.isLt pos]
  split <;> rfl

theorem mode44 (i : Sign44.Profile) (x : Fin base32) :
    1 < Sign44.source i ∧
    readWord (Sign44.source i) x = ((Sign44.maskWord i).read x).map Fin.val :=
  ⟨Nat.lt_of_lt_of_le (by decide) (Sign44.sizes i).2.2.1,readEq (Sign44.positive i) x⟩

theorem mode65 (i : Wide.Index) (x : Fin base32) :
    1 < Wide.source i ∧ readWord (Wide.source i) x = ((Stream.maskWord i).read x).map Fin.val :=
  ⟨(by have : ∀ j, 1 < Wide.source j := by decide +kernel
       exact this i),readEq (Wide.positive i) x⟩

#print axioms estimate
#print axioms exactResidue
#print axioms fitsWords
#print axioms mode44
#print axioms mode65
end LatticePost.Reference
