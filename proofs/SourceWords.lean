import SourceField
import ScalarResidue
import InputWords
import ScanBits

/-! Word loads from the input slice and the widening, comparison and
    correction at one iteration of the sampler. -/
namespace LatticePost.Reference.CSource
open CValue
open Seeded (Bytes)

theorem loadEq {n : Nat} (b : Bytes (4*n)) (size : 4*n ≤ base32) (i : Fin n) :
    4*i.val+3 < 4*n ∧ loadWord (Bits.read b) i.val = (InputWords.read b i).val := by
  have e : mul32 4 i.val = 4*i.val := Nat.mod_eq_of_lt (by unfold base32 at size; omega)
  refine ⟨by omega, ?_⟩
  simp only [loadWord,e,Bits.read,Nat.add_zero,dif_pos (show 4*i.val < 4*n by omega),
    dif_pos (show 4*i.val+1 < 4*n by omega),dif_pos (show 4*i.val+2 < 4*n by omega),
    dif_pos (show 4*i.val+3 < 4*n by omega)]
  rfl

theorem cutoffEq {s : Nat} (hs : 1 < s) :
    inverse s = base32/s ∧ cutoff (inverse s) s = base32/s*s := by
  have inv : inverse s = base32/s := by
    rw [inverse,Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (Nat.div_lt_self (by decide) hs)
  have wide : base32/s*s < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) (by decide)
  exact ⟨inv,by rw [cutoff,inv,mul64,Nat.mod_eq_of_lt wide]⟩

theorem chooseEq (x cut : Nat) :
    choose x cut = ScanBits.flag (decide (x < cut)) := by
  unfold choose
  cases decide (x < cut) <;> rfl

theorem offsetEq (x : Fin base32) {s : Nat} (hs : 1 < s) (size : s < base32) :
    offset x.val s (inverse s) = Reference.residue base32 x.val s ∧
    offset x.val s (inverse s) < s := by
  rw [offset,(cutoffEq hs).1,residueEq x hs size,exactResidue x.isLt (by omega)]
  exact ⟨rfl,Nat.mod_lt _ (by omega)⟩

#print axioms loadEq
#print axioms cutoffEq
#print axioms chooseEq
#print axioms offsetEq
end LatticePost.Reference.CSource
