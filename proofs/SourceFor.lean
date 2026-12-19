import LoopSource
import ScanBits

/-! Execute a guard before each iteration. The bounds on fuel and on
    unsigned counters are proved, including the final failed test. -/
namespace LatticePost.Reference.CSource
open CValue

def indices (test : Nat → Bool) (i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => if test i then i :: indices test (add32 i 1) n else []

theorem rangeCount {test : Nat → Bool} {stop : Nat}
    (guard : ∀ j, test j = true ↔ j < stop) (fit : stop < base32)
    (i fuel : Nat) (enough : stop ≤ i+fuel) :
    indices test i fuel = List.range' i (stop-i) := by
  induction fuel generalizing i with
  | zero => simp [indices,show stop-i = 0 by omega]
  | succ n ih =>
    simp only [indices,guard]
    split
    · have inc : add32 i 1 = i+1 := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) fit)
      rw [inc,ih _ (by omega),show stop-i = stop-(i+1)+1 by omega,List.range'_succ]
    · rw [show stop-i = 0 by omega,List.range'_zero]

theorem exitGuard {test : Nat → Bool} {stop : Nat}
    (guard : ∀ j, test j = true ↔ j < stop) (fit : stop < base32)
    (i fuel : Nat) (enough : stop ≤ i+fuel) :
    test (i + (indices test i fuel).length) = false := by
  rw [rangeCount guard fit i fuel enough,List.length_range']
  apply Bool.eq_false_iff.mpr
  intro h
  have := (guard _).mp h
  omega

theorem outerEq {words : Nat} (size : words < base32) :
    indices (outerGuard words) 0 words = List.range words ∧
    outerGuard words words = false := by
  rw [rangeCount (stop := words) (by simp [outerGuard]) size _ _ (by omega)]
  simp [List.range_eq_range',outerGuard]

theorem beginEq {i : Nat} (size : i+1 < base32) (z : Nat) :
    beginAt z i = first z i := by
  simp only [beginAt,decide_eq_true_eq,first]
  split
  · rfl
  · rw [subExact (Nat.lt_trans (Nat.lt_succ_self _) size) (by omega), add32]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) size)

def destinations (z extra i : Nat) :=
  indices (innerGuard extra i) (beginAt z i) (extra+1)

theorem innerEq {i : Nat} (size : i+1 < base32) (z extra : Nat) :
    destinations z extra i = MaskWrites.visits z extra i ∧
    innerGuard extra i (beginAt z i + (destinations z extra i).length) = false := by
  have guard : ∀ j, innerGuard extra i j = true ↔ j < min extra i + 1 := by
    intro j
    simp only [innerGuard,Bool.and_eq_true,decide_eq_true_eq]
    omega
  have fit : min extra i + 1 < base32 := Nat.lt_of_le_of_lt (by omega) size
  refine ⟨?_,exitGuard guard fit _ _ (by omega)⟩
  rw [destinations,rangeCount guard fit _ _ (by omega),beginEq size]
  rfl

#print axioms rangeCount
#print axioms exitGuard
#print axioms outerEq
#print axioms innerEq
end LatticePost.Reference.CSource
