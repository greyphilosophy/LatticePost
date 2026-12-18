import SourceStep

/-! Connect the two byte-buffer entry points to the existing samplers.
    Iteration, memory initialization and publication on success are the
    explicit model below. The generated expressions are in LoopSource. -/
namespace LatticePost.Reference.CSource
open Seeded (Bytes)

def words {n : Nat} (b : Bytes (4*n)) :=
  (indices (outerGuard n) 0 n).map (loadWord (Bits.read b))

theorem wordsEq {n : Nat} (b : Bytes (4*n)) (size : 4*n ≤ base32) :
    words b = (List.ofFn (InputWords.read b)).map Fin.val := by
  have fit : n < base32 := by unfold base32 at *; omega
  rw [words,(outerEq fit).1]
  apply List.ext_getElem (by simp)
  intro i a c
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact (loadEq b size ⟨i,by simpa using a⟩).2

def sampleBytes (z extra s : Nat) (b : Bytes (4*(z+extra))) : Option (List Nat) :=
  let st := (words b).foldl (tick z extra s) ⟨0,0,Array.replicate z 0⟩
  if done st.skipped extra = 1 then some st.out.toList else none

theorem doneEq (skips extra : Nat) : done skips extra = 1 ↔ skips ≤ extra := by
  by_cases h : skips ≤ extra
  · rw [done,decide_eq_true h]
    exact iff_of_true rfl h
  · rw [done,decide_eq_false h]
    exact iff_of_false (by decide) h

theorem sampleBytesEq {z extra s : Nat} (hs : 1 < s) (size : s < base32)
    (room : 4*(z+extra) ≤ base32) (b : Bytes (4*(z+extra))) :
    sampleBytes z extra s b =
      Reference.sample z extra s (List.ofFn (InputWords.read b)) := by
  have fit : z+extra < base32 := by unfold base32 at *; omega
  rw [← ScanArray.sampleEq (by omega : 0 < s),sampleBytes,wordsEq b room]
  rw [runsEq hs size _ _ (by simpa using fit) (by exact Nat.le_refl _) (by simp)]
  simp only [doneEq, ScanArray.sample]

theorem bytes44 (i : Sign44.Profile) (b : Bytes 4276) :
    sampleBytes 1024 45 (Sign44.source i) b =
    (Sign44.sampleWords i (InputWords.read (n := 1069) b)).map
      (fun z => (List.ofFn z).map Fin.val) := by
  have sizes : ∀ j, 1 < Sign44.source j ∧ Sign44.source j < base32 := by decide +kernel
  rw [sampleBytesEq (sizes i).1 (sizes i).2 (by decide)]
  exact Reference.sample44 i _

open Classical in
theorem bytes65 (i : Wide.Index) (b : Bytes 5300) (d : Wide.Bundle) :
    let x := InputWords.read (n := 1325) b
    sampleBytes 1280 45 (Wide.source i) b =
      if Stream.enough (Stream.maskWord i) 1280 x then
        some ((List.ofFn ((Stream.trade i (x,d)).2 i)).map Fin.val) else none := by
  have sizes : ∀ j, 1 < Wide.source j ∧ Wide.source j < base32 := by decide +kernel
  dsimp only
  rw [sampleBytesEq (sizes i).1 (sizes i).2 (by decide)]
  exact Reference.sample65 i _ d

#print axioms wordsEq
#print axioms sampleBytesEq
#print axioms bytes44
#print axioms bytes65
end LatticePost.Reference.CSource
