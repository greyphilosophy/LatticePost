import WideForgery

/-!
The explicit symbol frame in the forgery model is unique for a given
profile and response. The strategy cannot supply a different word.
-/
namespace LatticePost.Wide.ForgeryGame

private theorem ordered (x y h w : Int) (hw : 0 ≤ w) (lt : x < y) :
    (x-h)*w + (if x-h ≥ 0 then 1 else 0) + w ≤
    (y-h)*w + (if y-h ≥ 0 then 1 else 0) := by
  have le := Int.mul_le_mul_of_nonneg_right (show x-h+1 ≤ y-h by omega) hw
  rw [Int.add_mul,Int.one_mul] at le
  split <;> split <;> omega

theorem uniqueWord (m n : Frame) (z : Vec 1280) (same : m.idx = n.idx)
    (left : inBox (width m.idx) (lo m) z) (right : inBox (width n.idx) (lo n) z) :
    m = n := by
  cases m with | mk i x =>
    cases n with | mk j y =>
      change i = j at same
      subst j
      apply congrArg (Frame.mk i)
      funext k
      apply Fin.ext
      have l := left k
      have r := right k
      simp only [lo] at l r
      have w : 0 ≤ (width i : Int) := by omega
      rcases Nat.lt_trichotomy (x k).val (y k).val with lt|eq|gt
      · have h := ordered (x k).val (y k).val (halfRadix i) _ w (by omega)
        omega
      · exact eq
      · have h := ordered (y k).val (x k).val (halfRadix i) _ w (by omega)
        omega

set_option exponentiation.threshold 8000 in
/-- A union bound for a single job, before postchecks, with the full
    simulation allowance from exampleBudget. These are upper bounds. -/
theorem slowProfiles :
    let p := fun i : Index => width i ^ 1280
    let d := fun i : Index => source i ^ 1280
    (2^40*p 31*2^2092 + d 31)*1000 < 78*d 31*2^2092 ∧
    (2^40*p 32*2^2092 + d 32)*2^283 < d 32*2^2092 := by
  decide +kernel

#print axioms uniqueWord
#print axioms slowProfiles
end LatticePost.Wide.ForgeryGame
