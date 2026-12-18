import ScanBits

/-! A contiguous array refinement of the indexed mask write model. -/
namespace LatticePost.Reference.ScanArray
open ScanBits
set_option maxHeartbeats 1200000

abbrev Buffer := Nat → Nat
def tab (n : Nat) (f : Buffer) := Array.ofFn fun k : Fin n => f k.val
def get (a : Array Nat) (i : Nat) := a[i]?.getD 0

theorem getTab {n i : Nat} (f : Buffer) (h : i < n) : get (tab n f) i = f i := by
  rw [get,tab,Array.getElem?_ofFn,dif_pos h]
  rfl

theorem store (n : Nat) (f : Buffer) (j : Nat) (v : Nat → Nat) :
    (tab n f).setIfInBounds j (v (get (tab n f) j)) =
    tab n (fun k => if j = k then v (f k) else f k) := by
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_setIfInBounds,tab,Array.getElem?_ofFn,Array.size_ofFn]
  by_cases h : j = i
  · subst j
    by_cases ok : i < n
    · simp only [ok,if_true,dif_pos,get,Array.getElem?_ofFn,Option.getD_some]
    · simp [ok]
  · by_cases ok : i < n <;> simp [ok,h]

structure State where
  index : Nat
  skipped : Nat
  out : Array Nat

def pack (z : Nat) (s : Scan) : State := ⟨s.index,s.skipped,tab z s.out⟩

def write (i skips value : Nat) (active : Bool) (a : Array Nat) (j : Nat) :=
  let k := i-j
  a.setIfInBounds k (get a k ||| (value &&& mask (active && (skips == j))))

theorem writeEq (z i skips value : Nat) (active : Bool) (f : Buffer) (j : Nat) :
    write i skips value active (tab z f) j =
      tab z (MaskWrites.write i skips value active f j) :=
  store z f (i-j) (fun x => x ||| (value &&& mask (active && (skips == j))))

def next (z extra s : Nat) (st : State) (x : Fin base32) : State :=
  let active := decide (x.val < base32/s*s)
  let val := residue base32 x.val s
  ⟨st.index+1,st.skipped+(1-flag active),
    (MaskWrites.visits z extra st.index).foldl
      (write st.index st.skipped val active) st.out⟩

theorem nextEq (z extra s : Nat) (st : Scan) (x : Fin base32) :
    next z extra s (pack z st) x = pack z (MaskWrites.next z extra s st x) := by
  simp only [next,pack,MaskWrites.next]
  rw [List.foldl_hom (tab z) (writeEq z st.index st.skipped _ _)]

def sample (z extra s : Nat) (xs : List (Fin base32)) : Option (List Nat) :=
  let st := xs.foldl (next z extra s) ⟨0,0,Array.replicate z 0⟩
  if st.skipped ≤ extra then some st.out.toList else none

theorem start (z : Nat) : tab z (fun _ => 0) = Array.replicate z 0 := by
  apply Array.ext
  · simp [tab]
  · intro i a b
    simp [tab]

theorem sampleEq {s : Nat} (hs : 0 < s) (z extra : Nat) (xs : List (Fin base32)) :
    sample z extra s xs = Reference.sample z extra s xs := by
  have e : (⟨0,0,Array.replicate z 0⟩ : State) = pack z ⟨0,0,fun _ => 0⟩ := by
    rw [pack,start]
  rw [← MaskWrites.sampleEq hs,sample,e,List.foldl_hom (pack z) (nextEq z extra s)]
  simp only [MaskWrites.sample,pack,tab,Array.toList_ofFn]

#print axioms writeEq
#print axioms nextEq
#print axioms sampleEq
end LatticePost.Reference.ScanArray
