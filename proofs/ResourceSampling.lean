import StreamBuffers

/-! Bound internal expansion work without a fresh-seed assumption.
    This longer prefix is local to the reduction. -/
namespace LatticePost.Stream
open Classical PointMass ClassicalGame Transform Bounds
noncomputable section
set_option exponentiation.threshold 42000

private theorem remains (s : Tape) (n m : Nat) (done : (sample s n).length = 49)
    (le : n ≤ m) : sample s m = sample s n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold sample indices
  rw [List.ofFn_add,List.foldl_append]
  exact stable _ _ done _

private theorem sameDone (s : Tape) (n m : Nat) (hn : (sample s n).length = 49)
    (hm : (sample s m).length = 49) : sample s n = sample s m := by
  rcases Nat.le_total n m with h|h
  · exact (remains _ _ _ hn h).symm
  · exact remains _ _ _ hm h

theorem prefixAgrees (k : Nat) (s : Tape) (done : (sample s k).length = 49) :
    (expandTape s).val = sample s k := by
  have ex : ∃ n, (sample s n).length = 49 := ⟨k,done⟩
  have aux {v : List Term} (h : v.length = 49) (eq : v = sample s k) :
      (Subtype.mk v h : Challenge).val = sample s k := eq
  by_cases h : (sample s 248).length = 49
  · rw [expandTape,dif_pos h]
    exact aux h (sameDone s 248 k h done)
  · rw [expandTape,dif_neg h,dif_pos ex]
    exact aux (Classical.choose_spec ex) (sameDone s _ k (Classical.choose_spec ex) done)

def longOverflow (s : Tape) (x : Tuple 504 256) :=
  if ((List.ofFn x).foldl (insertAt s) []).length = 49 then 0 else 1

theorem longCount (s : Tape) :
    total (tuples 504 256).xs (longOverflow s) * 2^860 ≤ 256^504 := by
  refine tailCount highByte 18 (k := 456) (cap := 1072)
    (by decide) highCap (by decide +kernel) _ ?_ ?_
  · intro x; unfold longOverflow; split <;> decide
  · intro x h; unfold longOverflow at h
    split at h
    · exact False.elim (h rfl)
    · rename_i fail
      have e := rejected s (List.ofFn x) [] (by decide) fail
      rw [List.length_ofFn,List.length_nil] at e
      omega

theorem unionArithmetic :
    256^48 * 2^476 = 2^860 ∧ 2^104 * 2^205 = 2^309 := by decide +kernel

#print axioms prefixAgrees
#print axioms longCount
#print axioms unionArithmetic
end
end LatticePost.Stream
