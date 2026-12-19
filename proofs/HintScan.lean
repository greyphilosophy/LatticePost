import WireHint
import ScanBits

/-! Project the two nested loops of finish_trial onto each hint byte.
    Every slot is visited even after the weight exceeds the cap. -/
namespace LatticePost.Reference.HintScan
open Stream (Byte)
open Wire.Sparse
variable {rows : Nat}

structure State where
  count : Nat
  bad : Bool
  slot : Nat → Nat
  stop : Nat → Byte

def step (cap i : Nat) (bit : Bool) (s : State) : State :=
  let w := s.count + ScanBits.flag bit
  { count := w
    bad := s.bad || decide (w > cap)
    slot := fun j => s.slot j |||
      ((i &&& ScanBits.mask (bit && decide (s.count = j))) % 256)
    stop := fun r => if i/256 = r then Fin.ofNat 256 w else s.stop r }

def run (cap : Nat) (h : Bits rows) : Nat → State
  | 0 => ⟨0,false,fun _ => 0,fun _ => 0⟩
  | i+1 => step cap i (marked h i) (run cap h i)

def prefixAt (h : Bits rows) (n : Nat) :=
  ((List.range n).filter (marked h)).map (Fin.ofNat 256)

def atSlot (xs : List Byte) (j : Nat) := (xs[j]?.getD 0).val

theorem appendSlot (xs : List Byte) (i j : Nat) :
    atSlot (xs ++ [Fin.ofNat 256 i]) j =
      atSlot xs j ||| (if xs.length = j then i%256 else 0) := by
  unfold atSlot
  by_cases lt : j < xs.length
  · rw [List.getElem?_append_left lt,if_neg (by omega),Nat.or_zero]
  rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega : xs.length ≤ j)]
  by_cases eq : xs.length = j
  · subst j
    rw [Nat.sub_self,if_pos rfl]
    exact (Nat.zero_or _).symm
  · rw [List.getElem?_eq_none (by simp; omega),if_neg eq,Nat.or_zero]

theorem invariant (cap : Nat) (h : Bits rows) (n : Nat) (fit : n ≤ base32) :
    (run cap h n).count = (prefixAt h n).length ∧
    (run cap h n).bad = decide ((prefixAt h n).length > cap) ∧
    ∀ j, (run cap h n).slot j = atSlot (prefixAt h n) j := by
  induction n with
  | zero => simp [run,prefixAt,atSlot]
  | succ i ih =>
    obtain ⟨hc,hb,hs⟩ := ih (by omega)
    have fit' : i < base32 := fit
    have next : prefixAt h (i+1) = prefixAt h i ++
        (if marked h i then [Fin.ofNat 256 i] else []) := by
      cases e : marked h i <;> simp [prefixAt,List.range_succ,e]
    rw [next,run]
    simp only [step,hc,hb,hs,ScanBits.take fit']
    cases e : marked h i
    · simp [ScanBits.flag]
    · simp only [ScanBits.flag,if_true,List.length_append,List.length_cons,List.length_nil,
        Bool.true_and,decide_eq_true_eq]
      refine ⟨True.intro,?_,?_⟩
      · apply Bool.eq_iff_iff.mpr
        simp
        omega
      · intro j
        rw [appendSlot]
        split <;> rfl

theorem lastStop (cap : Nat) (h : Bits rows) (r n : Nat)
    (after : (r+1)*256 ≤ n) (fit : n ≤ base32) :
    (run cap h n).stop r = Fin.ofNat 256 (pool h (r+1)).length := by
  induction n with
  | zero => omega
  | succ i ih =>
    by_cases done : (r+1)*256 ≤ i
    · have skip : i/256 ≠ r := by omega
      simp only [run,step,skip,if_false]
      exact ih done (by omega)
    · have eq : i+1 = (r+1)*256 := by omega
      have count := (invariant cap h (i+1) fit).1
      rw [eq] at count
      have slot : (run cap h (i+1)).stop r = Fin.ofNat 256 (run cap h (i+1)).count := by
        simp only [run,step,if_pos (by omega : i/256 = r)]
      rw [slot,eq,count]
      rfl

#print axioms invariant
#print axioms lastStop
end LatticePost.Reference.HintScan
