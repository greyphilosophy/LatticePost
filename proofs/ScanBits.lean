import MaskScan

/-! Interpret the unsigned mask in both scans, and project the complete
    sequence of OR writes onto each destination. -/
namespace LatticePost.Reference.ScanBits

def flag (b : Bool) : Nat := if b then 1 else 0
def mask (b : Bool) := (base32 - flag b) % base32
def select (x y : Nat) (b : Bool) :=
  let m := mask b
  (x &&& (base32-1-m)) ||| (y &&& m)

theorem take {x : Nat} (fit : x < base32) (b : Bool) :
    x &&& mask b = if b then x else 0 := by
  cases b
  · exact Nat.and_zero _
  · change x &&& (2^32-1) = x
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt fit]

theorem choose {x y : Nat} (fx : x < base32) (fy : y < base32) (b : Bool) :
    select x y b = if b then y else x := by
  have e : base32-1-mask b = mask (!b) := by cases b <;> decide
  rw [select]
  rw [e,take fx,take fy]
  cases b <;> simp

def run (xs : List Nat) (pick : Nat) (active : Bool) (v : Nat → Nat) (out : Nat) :=
  xs.foldl (fun a j => a ||| (v j &&& mask (active && (pick == j)))) out

theorem read (xs : List Nat) (pick : Nat) (active : Bool) (v : Nat → Nat)
    (fit : ∀ j, v j < base32) (out : Nat) :
    run xs pick active v out = out |||
      (if active = true ∧ pick ∈ xs then v pick else 0) := by
  induction xs generalizing out with
  | nil => simp [run]
  | cons x xs ih =>
    rw [run,List.foldl_cons,← run,ih,take (fit x),Nat.or_assoc]
    by_cases h : pick = x
    · subst x
      cases active <;> by_cases mem : pick ∈ xs <;> simp [mem]
    · simp [h]

end LatticePost.Reference.ScanBits

namespace LatticePost.Reference.MaskWrites
open ScanBits

def visits (z extra i : Nat) := List.range' (first z i) (min extra i+1-first z i)

theorem visited {z extra i j : Nat} :
    j ∈ visits z extra i ↔ first z i ≤ j ∧ j ≤ extra ∧ j ≤ i := by
  simp only [visits,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨_,_,rfl⟩
    omega
  · intro h
    exact ⟨j-first z i,by omega,by omega⟩

theorem address {z extra i j : Nat} (mem : j ∈ visits z extra i) :
    j ≤ i ∧ i-j < z := by
  have h := visited.mp mem
  unfold first at h
  split at h <;> omega

def write (i skipped val : Nat) (active : Bool) (out : Nat → Nat)
    (j k : Nat) :=
  if i-j = k then out k ||| (val &&& mask (active && (skipped == j))) else out k

theorem projected (i skipped val : Nat) (active : Bool) (out : Nat → Nat)
    (xs : List Nat) (k : Nat) :
    xs.foldl (write i skipped val active) out k =
      run xs skipped active (fun j => if i-j = k then val else 0) (out k) := by
  induction xs generalizing out with
  | nil => rfl
  | cons j xs ih =>
    rw [List.foldl_cons,ih,run,run,List.foldl_cons]
    by_cases hit : i-j = k <;> simp [write,hit]

def next (z extra s : Nat) (st : Scan) (x : Fin base32) : Scan :=
  let active := decide (x.val < base32/s*s)
  let val := residue base32 x.val s
  ⟨st.index+1,st.skipped+(1-flag active),
    (visits z extra st.index).foldl (write st.index st.skipped val active) st.out⟩

theorem nextEq {s : Nat} (hs : 0 < s) (z extra : Nat) (st : Scan) (x : Fin base32) :
    next z extra s st x = step z extra st (readWord s x) := by
  have fit : residue base32 x.val s < base32 := by
    rw [exactResidue x.isLt hs]
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) x.isLt
  have get (active : Bool) (k : Nat) :=
    read (visits z extra st.index) st.skipped active
      (fun j => if st.index-j = k then residue base32 x.val s else 0)
      (by intro j; dsimp only; split; exact fit; decide) (st.out k)
  by_cases h : x.val < base32/s*s
  · simp only [next,readWord,h,decide_true,if_true,step,flag,Nat.sub_self,Nat.add_zero]
    congr 1
    funext k
    rw [projected,get]
    simp only [visited]
    grind
  · simp only [next,readWord,h,decide_false,if_false,step,flag]
    congr 1
    funext k
    rw [projected,get]
    simp

def sample (z extra s : Nat) (xs : List (Fin base32)) : Option (List Nat) :=
  let st := xs.foldl (next z extra s) ⟨0,0,fun _ => 0⟩
  if st.skipped ≤ extra then some (List.ofFn fun i : Fin z => st.out i.val) else none

theorem sampleEq {s : Nat} (hs : 0 < s) (z extra : Nat) (xs : List (Fin base32)) :
    sample z extra s xs = Reference.sample z extra s xs := by
  have e : next z extra s = fun st x => step z extra st (readWord s x) :=
    funext fun st => funext fun x => nextEq hs _ _ st x
  rw [sample,Reference.sample,scan,List.foldl_map,e]

#print axioms address
#print axioms nextEq
#print axioms sampleEq
end LatticePost.Reference.MaskWrites
