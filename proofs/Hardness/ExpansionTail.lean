import ResourceSampling
import Hardness.FiniteGap

/-!
Deterministic completion of the shared expansion tape from a list of
accepted positions. The independent-byte law selecting the plan is a separate obligation.
-/
namespace LatticePost.ExpansionTail
open Classical PointMass ClassicalGame Transform Bounds Seeded Stream
noncomputable section

-- One possible accepted byte for each of the 49 steps, by position count.
abbrev Plan := (k : Fin 49) → Fin (208+k.val)

def choice (p : Plan) (k : Nat) : Byte :=
  if h : k < 49 then
    let i := p ⟨k,h⟩
    ⟨i.val,by have := i.isLt; omega⟩
  else 0

theorem allowed (p : Plan) (k : Nat) (h : k < 49) : (choice p k).val ≤ 207+k := by
  simp only [choice,dif_pos h]
  have hx : (p ⟨k,h⟩).val < 208 + k := (p ⟨k,h⟩).isLt
  omega

def remaining (p : Plan) (k : Nat) : Nat → List Byte
  | 0 => []
  | n+1 => choice p k :: remaining p (k+1) n

theorem cap (s : Stream.Tape) (xs : List Term) (ok : xs.length ≤ 49) (js : List Byte) :
    (js.foldl (insertAt s) xs).length ≤ 49 := by
  induction js generalizing xs with
  | nil => exact ok
  | cons j js ih =>
    rw [List.foldl_cons]
    apply ih
    unfold insertAt
    split
    · simp only [List.length_cons,List.length_map]; omega
    · exact ok

theorem finish (s : Stream.Tape) (p : Plan) (xs : List Term) (n : Nat) (ok : xs.length+n = 49) :
    ((remaining p xs.length n).foldl (insertAt s) xs).length = 49 := by
  induction n generalizing xs with
  | zero => exact ok
  | succ n ih =>
    rw [remaining,List.foldl_cons]
    have lt : xs.length < 49 := by omega
    have grow : (insertAt s xs (choice p xs.length)).length = xs.length + 1 := by
      simp only [insertAt,dif_pos (And.intro lt (allowed p xs.length lt)),
        List.length_cons,List.length_map]
    rw [← grow]
    exact ih _ (by omega)

theorem agrees (s : Stream.Tape) (p : Plan) (n k : Nat)
    (tape : indices s k =
      indices s n ++ remaining p (sample s n).length (49-(sample s n).length)) :
    (expandTape s).val =
      (remaining p (sample s n).length (49-(sample s n).length)).foldl
        (insertAt s) (sample s n) := by
  have h : (sample s n).length ≤ 49 := cap s [] (by decide) _
  have step : sample s k =
      (remaining p (sample s n).length (49-(sample s n).length)).foldl
        (insertAt s) (sample s n) := by
    rw [Stream.sample,tape,List.foldl_append]
    rfl
  have e : (sample s k).length = 49 := by
    rw [step]
    exact finish s p _ _ (by omega)
  exact (prefixAgrees k s e).trans step

theorem skips (s : Stream.Tape) (xs : List Term) (j : Byte) (high : 207+xs.length < j.val) :
    insertAt s xs j = xs := by simp [insertAt,Nat.not_le.mpr high]

#print axioms allowed
#print axioms cap
#print axioms finish
#print axioms agrees
#print axioms skips
end
end LatticePost.ExpansionTail
