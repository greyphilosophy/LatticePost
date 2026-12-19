import HintStores

/-! Refine the sparse hint scan on one memory, including temporary
    row counts above 255 before a rejected suffix is cleared. -/
namespace LatticePost.Reference.CSource.HintLoop
open Writer (Memory)
open Wire.Sparse (Bits marked)
open HintScan (State)

structure Result where
  weight : Nat
  bad : Bool
  data : Memory

def step (p : Layout) (i : Nat) (bit : Bool) (s : Result) : Result :=
  let mem := scan p i s.weight bit s.data p.cap
  let w := advance s.weight bit.toNat
  let e := endpoint p.start p.cap i w
  ⟨w,s.bad || excess w p.cap,fun k => if k = e.1 then Fin.ofNat 256 e.2 else mem k⟩

def run (p : Layout) (h : Bits p.rows) (a : Memory) : Nat → Result
  | 0 => ⟨0,false,a⟩
  | i+1 => step p i (marked h i) (run p h a i)

def outside (p : Layout) (k : Nat) := k < p.start ∨ p.start+p.cap+p.rows ≤ k

structure Agrees (p : Layout) (a : Memory) (s : Result) (ref : State) : Prop where
  weight : s.weight = ref.count
  bad : s.bad = ref.bad
  slots : ∀ j < p.cap, (s.data (p.start+j)).val = ref.slot j
  stops : ∀ r < p.rows, s.data (p.start+p.cap+r) = ref.stop r
  frame : ∀ k, outside p k → s.data k = a k

theorem stepEq {p : Layout} (ok : p.valid) {i : Nat} (lt : i < p.rows*256)
    {a : Memory} {s : Result} {ref : State} (matchesState : Agrees p a s ref)
    (count : ref.count ≤ i) (bit : Bool) :
    Agrees p a (step p i bit s) (HintScan.step p.cap i bit ref) := by
  have width := ok.2
  have inc := advanceEq count (by omega : i+1 < base32) bit
  have row : i/256 < p.rows := by omega
  obtain ⟨w,b,sl,st,fr⟩ := matchesState
  constructor
  · simp only [step,HintScan.step,w,inc]
  · simp only [step,HintScan.step,excess,w,inc,b]
  · intro j hj
    simp only [step,HintScan.step,endEq ok lt,if_neg (by omega :
      p.start+j ≠ p.start+p.cap+i/256),w]
    rw [scanEq ok _ _ _ _ _ (by omega),if_pos hj,sl j hj]
  · intro r hr
    simp only [step,HintScan.step,endEq ok lt,w,inc]
    rw [scanFrame ok _ _ _ _ _ (by omega),st r hr]
    by_cases eq : i/256 = r
    · rw [if_pos (by omega),if_pos eq]
      exact Fin.ext (Nat.mod_mod _ _)
    · rw [if_neg (by omega),if_neg eq]
  · intro k miss
    have h := miss
    unfold outside at h
    simp only [step,endEq ok lt,if_neg (by omega : k ≠ p.start+p.cap+i/256)]
    rw [scanFrame ok _ _ _ _ _ (by omega),fr k miss]

theorem weightBound {p : Layout} (h : Bits p.rows) (i : Nat) :
    (HintScan.run p.cap h i).count ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    simp only [HintScan.run,HintScan.step,ScanBits.flag]
    split <;> omega

theorem runEq {p : Layout} (ok : p.valid) (h : Bits p.rows) (a : Memory)
    (zero : Writer.cleared p.start (p.cap+p.rows) a) (n : Nat) (le : n ≤ p.rows*256) :
    Agrees p a (run p h a n) (HintScan.run p.cap h n) := by
  induction n with
  | zero =>
    refine ⟨rfl,rfl,?_,?_,fun _ _ => rfl⟩
    · intro j hj
      exact congrArg Fin.val (zero ⟨j,by omega⟩)
    · intro r hr
      rw [Nat.add_assoc]
      exact zero ⟨p.cap+r,by omega⟩
  | succ i ih =>
    exact stepEq ok le (ih (by omega)) (weightBound h i) _

def bytes (p : Layout) (s : Result) :=
  List.ofFn (Writer.slice p.start p.cap s.data) ++
  List.ofFn (Writer.slice (p.start+p.cap) p.rows s.data)

theorem finalEq {p : Layout} (ok : p.valid) (h : Bits p.rows) (a : Memory)
    (zero : Writer.cleared p.start (p.cap+p.rows) a) :
    let s := run p h a (p.rows*256)
    s.bad = (HintScan.run p.cap h (p.rows*256)).bad ∧
    bytes p s = HintScan.bytes p.cap h ∧
    (∀ k, outside p k → s.data k = a k) := by
  have same := runEq ok h a zero _ (Nat.le_refl _)
  refine ⟨same.bad,?_,same.frame⟩
  rw [bytes,HintScan.bytes,HintScan.slots]
  congr 1
  · apply congrArg List.ofFn
    funext j
    rw [← same.slots j.val j.isLt]
    exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _)).symm
  · apply congrArg List.ofFn
    funext r
    exact same.stops r.val r.isLt

#print axioms stepEq
#print axioms runEq
#print axioms finalEq
end LatticePost.Reference.CSource.HintLoop
