import ScalarSource
import WordArithmetic

/-! The widened product, narrowing and both unsigned subtractions agree
    with the one-correction model. The sampler only uses s > 1. -/
namespace LatticePost.Reference.CSource
open CValue

private theorem corrected (a s : Nat) (fits : a < base32) (size : s < base32) :
    sub32 a (mul32 (u32 (flag (decide (a ≥ s)))) s) =
      if a ≥ s then a - s else a := by
  by_cases h : a ≥ s
  · rw [if_pos h, decide_eq_true h, show u32 (flag true) = 1 by decide,
      show mul32 1 s = s by unfold mul32; rw [Nat.one_mul, Nat.mod_eq_of_lt size]]
    exact subExact fits h
  · rw [if_neg h, decide_eq_false h, show u32 (flag false) = 0 by decide,
      show mul32 0 s = 0 by simp [mul32], subExact fits (Nat.zero_le a), Nat.sub_zero]

theorem residueEq (x : Fin base32) {s : Nat} (hs : 1 < s) (size : s < base32) :
    residue x.val s (base32/s) = x.val % s := by
  obtain ⟨_,prod,_,g,le,rem⟩ := fitsWords x hs
  have cast : narrow (mul64 x.val (base32/s) >>> 32) = guess base32 x.val s := by
    unfold narrow mul64
    rw [Nat.mod_eq_of_lt prod, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt g
  have mult : mul32 (guess base32 x.val s) s = guess base32 x.val s * s :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le x.isLt)
  unfold residue
  dsimp only
  rw [cast, mult, subExact x.isLt le, corrected _ _ rem size]
  exact exactResidue x.isLt (by omega)

theorem sourceWord (x : Fin base32) {s : Nat} (hs : 1 < s) (size : s < base32) :
    (if x.val < mul64 (narrow (base32/s)) s then some (residue x.val s (base32/s))
      else none) = readWord s x := by
  obtain ⟨inv,_,cut,_⟩ := fitsWords x hs
  have bound : base32/s*s < 18446744073709551616 :=
    Nat.lt_of_le_of_lt cut (by decide)
  unfold mul64 narrow readWord
  rw [Nat.mod_eq_of_lt inv, Nat.mod_eq_of_lt bound, residueEq x hs size,
      exactResidue x.isLt (by omega)]

#print axioms residueEq
#print axioms sourceWord
end LatticePost.Reference.CSource
