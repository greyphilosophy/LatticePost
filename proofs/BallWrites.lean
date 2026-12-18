import SignBuffer
import ScanArray

/-! A candidate scans all coefficients twice. First read the previous
    value. Then move it and place the sign. Inactive candidates still
    execute the two scans. -/
namespace LatticePost.Reference.BallWrites
open ScanBits
open ScanArray (Buffer)
open Stream (Byte)
open Transform (Poly)
set_option maxHeartbeats 1600000

abbrev Raw := Nat × Buffer
def encode (p : Poly) (k : Nat) := (p (Fin.ofNat 256 k)).val
def view (s : Ball.State) : Raw := (s.1, encode s.2)

theorem fit (p : Poly) (k : Nat) : encode p k < base32 :=
  Nat.lt_trans (p (Fin.ofNat 256 k)).isLt (by decide)

def old (buf : Buffer) (j : Nat) := run (List.range 256) j true buf 0

theorem enc (p : Poly) (k : Byte) : encode p k.val = (p k).val := by
  rw [encode,show Fin.ofNat 256 k.val = k from Fin.ext (Nat.mod_eq_of_lt k.isLt)]

theorem prev (p : Poly) (j : Byte) : old (encode p) j.val = (p j).val := by
  rw [old,read _ _ _ _ (fit p)]
  simp [List.mem_range.mpr j.isLt,enc]

def change (prev sign i j : Nat) (active : Bool) (k x : Nat) :=
  select (select x prev (active && (i == k))) sign (active && (j == k))

def store (prev sign i j : Nat) (active : Bool) (buf : Buffer) (k pos : Nat) :=
  if k = pos then change prev sign i j active k (buf k) else buf pos

theorem project (prev sign i j : Nat) (active : Bool) (buf : Buffer) (ks : List Nat)
    (nd : ks.Nodup) (pos : Nat) :
    ks.foldl (store prev sign i j active) buf pos =
      if pos ∈ ks then change prev sign i j active pos (buf pos) else buf pos := by
  induction ks generalizing buf with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨no,unique⟩ := List.nodup_cons.mp nd
    rw [List.foldl_cons,ih _ unique]
    by_cases eq : k = pos
    · subst k
      simp [no,store]
    · simp [store,eq,Ne.symm eq]

def next (tau n : Nat) (s : Stream.Tape) (st : Raw) (j : Byte) : Raw :=
  let i := n+st.1
  let active := decide (st.1 < tau) && decide (j.val ≤ i)
  let sign := SignBuffer.coefficient s st.1
  let v := old st.2 j.val
  (st.1+flag active,(List.range 256).foldl (store v sign i j.val active) st.2)

theorem chooseTwice {x prev sign : Nat} (fx : x < base32) (fp : prev < base32)
    (fs : sign < base32) (i j k : Nat) (active : Bool) :
    change prev sign i j active k x =
      if active && (j == k) then sign else if active && (i == k) then prev else x := by
  rw [change,choose fx fp]
  exact choose (by split <;> assumption) fs _

/-- The poststate has the same count and the same entire array prefix.
    Values outside the 256-element buffer have no semantics. -/
def tab (st : Raw) := (st.1,ScanArray.tab 256 st.2)

theorem nextEq {tau n : Nat} (room : n+tau = 256) (top : tau < 64)
    (s : Stream.Tape) (st : Ball.State) (ok : st.1 ≤ tau) (j : Byte) :
    tab (next tau n s (view st) j) =
      tab (view (Ball.step tau n (Stream.sign s) st j)) := by
  let b := Stream.sign s st.1
  let i := n+st.1
  have sign := SignBuffer.signed s st.1 (by omega)
  have fs : (Ball.value b).val < base32 := Nat.lt_trans (Ball.value b).isLt (by decide)
  have fp : (st.2 j).val < base32 := Nat.lt_trans (st.2 j).isLt (by decide)
  have atK (k : Byte) (active : Bool) :
      (List.range 256).foldl (store (st.2 j).val (Ball.value b).val i j.val active)
        (encode st.2) k.val =
        if active && (j.val == k.val) then (Ball.value b).val
        else if active && (i == k.val) then (st.2 j).val else (st.2 k).val := by
    rw [project _ _ _ _ _ _ _ List.nodup_range,if_pos (List.mem_range.mpr k.isLt),
      chooseTwice (fit _ _) fp fs,enc]
  simp only [tab,next,view,sign,prev,Ball.step,ScanArray.tab]
  split
  · rename_i h
    simp only [h.1,h.2,decide_true,Bool.and_true,flag,if_true]
    refine congrArg (fun f : Fin 256 → Nat => (_,Array.ofFn f)) ?_
    funext k
    rw [atK k true,enc,Ball.twoWrites]
    have eq : (Fin.ofNat 256 i).val = i := Nat.mod_eq_of_lt (by unfold i; omega)
    simp only [Bool.true_and,beq_iff_eq,Fin.ext_iff,show (Fin.ofNat 256 (n+st.1)).val = i from eq]
    split <;> first | rfl | split <;> rfl
  · rename_i h
    have no : (decide (st.1 < tau) && decide (j.val ≤ n+st.1)) = false := by
      simp only [Bool.and_eq_false_iff,decide_eq_false_iff_not]
      omega
    simp only [no,flag,Bool.false_eq_true,if_false,Nat.add_zero]
    refine congrArg (fun f : Fin 256 → Nat => (_,Array.ofFn f)) ?_
    funext k
    rw [atK k false,enc]
    rfl

#print axioms prev
#print axioms nextEq
end LatticePost.Reference.BallWrites
