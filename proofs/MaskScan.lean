import WordArithmetic

/-! Ordered compaction of the finite word buffer. We project the inner
    loop of sample onto one output cell. All inactive masked updates OR
    zero. If take holds, only j = skipped can contribute a value. -/
namespace LatticePost.Reference

def first (z i : Nat) := if i < z then 0 else i - z + 1

theorem selected {i j k z extra skipped : Nat} (hj : j = skipped) (hs : skipped ≤ i)
    (room : skipped ≤ extra) (hk : k < z) :
    first z i ≤ j ∧ j ≤ extra ∧ j ≤ i ∧ i - j = k ↔ k = i - skipped := by
  unfold first; split <;> omega

structure Scan where
  index : Nat
  skipped : Nat
  out : Nat → Nat

def step (z extra : Nat) (s : Scan) (x : Option Nat) : Scan :=
  match x with
  | none => ⟨s.index+1, s.skipped+1, s.out⟩
  | some v =>
    let j := s.skipped
    ⟨s.index+1, j, fun k =>
      s.out k ||| (if first z s.index ≤ j ∧ j ≤ extra ∧ j ≤ s.index ∧ s.index - j = k
        then v else 0)⟩

def scan (z extra : Nat) (xs : List (Option Nat)) :=
  xs.foldl (step z extra) (⟨0,0,fun _ => 0⟩ : Scan)

def kept (xs : List (Option Nat)) := xs.filterMap id

def Good (z extra : Nat) (xs : List (Option Nat)) : Prop :=
  let s := scan z extra xs
  s.index = xs.length ∧ s.skipped + (kept xs).length = xs.length ∧
    (s.skipped ≤ extra → ∀ k, k < z → s.out k = (kept xs)[k]?.getD 0)

theorem extend (z extra : Nat) (xs : List (Option Nat)) (x : Option Nat) (h : Good z extra xs) :
    Good z extra (xs ++ [x]) := by
  have eq : scan z extra (xs ++ [x]) = step z extra (scan z extra xs) x := by
    rw [scan,List.foldl_append]; rfl
  obtain ⟨num,count,buf⟩ := h
  unfold Good
  rw [eq]
  cases x with
  | none =>
    have hkeep : kept (xs ++ [none]) = kept xs := by simp [kept]
    simp only [step,hkeep,List.length_append,List.length_cons,List.length_nil,num]
    exact ⟨trivial,by omega,fun room => buf (by omega)⟩
  | some v =>
    have hkeep : kept (xs ++ [some v]) = kept xs ++ [v] := by simp [kept]
    simp only [step,hkeep,List.length_append,List.length_cons,List.length_nil]
    refine ⟨by omega,by omega,?_⟩
    intro room k hk
    simp only [selected (i := (scan z extra xs).index) rfl (by omega) room hk,buf room k hk]
    rw [show (scan z extra xs).index - (scan z extra xs).skipped = (kept xs).length by omega]
    by_cases before : k < (kept xs).length
    · rw [if_neg (by omega),Nat.or_zero,List.getElem?_append_left before]
    · rw [List.getElem?_eq_none (by omega),List.getElem?_append_right (by omega)]
      simp only [Option.getD_none,Nat.zero_or]
      split
      · rename_i e; rw [e,Nat.sub_self]; rfl
      · rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem invariant (z extra : Nat) (xs : List (Option Nat)) : Good z extra xs := by
  have aux (rs : List (Option Nat)) : Good z extra rs.reverse := by
    induction rs with
    | nil =>
      refine ⟨rfl,rfl,?_⟩
      intro _ k _
      simp [scan,kept]
    | cons x rs ih => rw [List.reverse_cons]; exact extend _ _ _ _ ih
  simpa using aux xs.reverse

theorem finished (z extra : Nat) (xs : List (Option Nat)) (size : xs.length = z + extra) :
    ((scan z extra xs).skipped ≤ extra ↔ z ≤ (kept xs).length) ∧
    ((scan z extra xs).skipped ≤ extra →
      List.ofFn (fun i : Fin z => (scan z extra xs).out i.val) = (kept xs).take z) := by
  obtain ⟨_,count,buf⟩ := invariant z extra xs
  refine ⟨by omega,?_⟩
  intro ok
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_ofFn,List.getElem?_take]
  by_cases hk : k < z
  · rw [dif_pos hk,if_pos hk,buf ok k hk,List.getElem?_eq_getElem (by omega)]; rfl
  · rw [dif_neg hk,if_neg hk]

open PointMass Classical

def sample (z extra s : Nat) (xs : List (Fin base32)) : Option (List Nat) :=
  let state := scan z extra (xs.map (readWord s))
  if state.skipped ≤ extra then some (List.ofFn fun i : Fin z => state.out i.val) else none

theorem sampled {z extra s : Nat} (pos : 0 < s) (xs : Tuple (z+extra) base32) :
    sample z extra s (List.ofFn xs) =
      if Stream.enough (Stream.residueCodec base32 s pos) z xs then
        some ((((Stream.asList xs).val.filterMap
          (Stream.residueCodec base32 s pos).read).take z).map Fin.val)
      else none := by
  let words := (List.ofFn xs).map (readWord s)
  have counts := finished z extra words (by simp [words])
  have order : kept words =
      (((Stream.asList xs).val.filterMap (Stream.residueCodec base32 s pos).read).map Fin.val) := by
    simp only [kept,words,List.filterMap_map,List.map_filterMap,Stream.asList]
    exact congrArg (fun g => (List.ofFn xs).filterMap g) (funext (readEq pos))
  have cut : (scan z extra words).skipped ≤ extra ↔
      Stream.enough (Stream.residueCodec base32 s pos) z xs := by
    rw [counts.1,order,List.length_map]; rfl
  unfold sample
  by_cases good : (scan z extra words).skipped ≤ extra
  · rw [if_pos good,if_pos (cut.mp good),counts.2 good,order,List.map_take]
  · rw [if_neg good,if_neg (mt cut.mpr good)]

theorem sample44 (i : Sign44.Profile) (x : Sign44.RandomMask) :
    sample 1024 45 (Sign44.source i) (List.ofFn x) =
    (Sign44.sampleWords i x).map (fun z => (List.ofFn z).map Fin.val) := by
  rw [sampled (z := 1024) (extra := 45) (Sign44.positive i) x, Sign44.sampleWords]
  unfold Sign44.maskWord
  split
  · rename_i ok
    simp only [Option.map_some,Sign44.used i x _ ok]
    rfl
  · rfl

theorem sample65 (i : Wide.Index) (x : Stream.RandomMask) (d : Wide.Bundle) :
    sample 1280 45 (Wide.source i) (List.ofFn x) =
      if Stream.enough (Stream.maskWord i) 1280 x then
        some ((List.ofFn ((Stream.trade i (x,d)).2 i)).map Fin.val) else none := by
  rw [sampled (z := 1280) (extra := 45) (Wide.positive i) x]
  unfold Stream.maskWord
  split
  · rename_i ok; rw [Stream.used i x d ok]; rfl
  · rfl

#print axioms selected
#print axioms invariant
#print axioms finished
#print axioms sample44
#print axioms sample65
end LatticePost.Reference
