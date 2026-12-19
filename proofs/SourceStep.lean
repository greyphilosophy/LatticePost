import SourceStore

/-! Compose one iteration and then the full loop. Index and skip
    counters stay in range, including on a rejected sample. -/
namespace LatticePost.Reference.CSource
open CValue
open ScanArray (State)

def tick (z extra s : Nat) (st : State) (x : Nat) : State :=
  let inv := inverse s
  let take := choose x (cutoff inv s)
  let value := offset x s inv
  let out := (destinations z extra st.index).foldl
    (store st.index st.skipped value take) st.out
  ⟨add32 st.index 1,bump st.skipped take,out⟩

theorem tickEq {z extra s : Nat} (hs : 1 < s) (size : s < base32)
    (st : State) (x : Fin base32) (room : st.index+1 < base32)
    (bound : st.skipped ≤ st.index) :
    tick z extra s st x.val = ScanArray.next z extra s st x := by
  have space := Nat.lt_of_le_of_lt (Nat.add_le_add_right bound 1) room
  have inc : add32 st.index 1 = st.index+1 := Nat.mod_eq_of_lt room
  simp only [tick,chooseEq,(cutoffEq hs).2,(offsetEq x hs size).1,bumpEq space,inc]
  rw [storesEq (z := z) (extra := extra) room _ _ _ _ (fun _ h => h) st.out,
      (innerEq room z extra).1]
  rfl

theorem progress (z extra s : Nat) (st : State) (x : Fin base32)
    (count : st.skipped ≤ st.index) (len : st.out.size = z) :
    let st' := ScanArray.next z extra s st x
    st'.index = st.index+1 ∧ st'.skipped ≤ st'.index ∧ st'.out.size = z := by
  refine ⟨rfl,?_,?_⟩
  · exact Nat.add_le_add count (Nat.sub_le ..)
  · have same (js : List Nat) (a : Array Nat) (v : Nat) (b : Bool) :
        (js.foldl (ScanArray.write st.index st.skipped v b) a).size = a.size := by
      induction js generalizing a with
      | nil => rfl
      | cons j js ih => rw [List.foldl_cons,ih]; simp [ScanArray.write]
    simp only [ScanArray.next,same,len]

theorem runsEq {z extra s : Nat} (hs : 1 < s) (size : s < base32)
    (xs : List (Fin base32)) (st : State) (room : st.index+xs.length < base32)
    (bound : st.skipped ≤ st.index) (len : st.out.size = z) :
    (xs.map Fin.val).foldl (tick z extra s) st = xs.foldl (ScanArray.next z extra s) st := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨inc,count,newLen⟩ := progress z extra s st x bound len
    rw [List.length_cons] at room
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,
        tickEq hs size st x (by omega) bound]
    exact ih _ (by omega) count newLen

#print axioms tickEq
#print axioms progress
#print axioms runsEq
end LatticePost.Reference.CSource
