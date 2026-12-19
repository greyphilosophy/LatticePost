import HintExpressions
import WriterArray

/-! Execute each masked slot update and the unconditional row endpoint
    store in one suffix buffer. Indices in this file are suffix-relative. -/
namespace LatticePost.Reference.CSource.HintLoop
open CValue
open Writer (Memory)

def Layout.valid (p : Layout) :=
  p.start + p.cap + p.rows < 2147483648 ∧ p.rows*256 < base32

theorem layouts : layout44.valid ∧ layout65.valid := by
  unfold Layout.valid
  decide

def ops (p : Layout) (i weight : Nat) (bit : Bool) (len : Nat) :=
  (List.range len).map fun j => slot p.start i j bit.toNat weight

def scan (p : Layout) (i weight : Nat) (bit : Bool) (a : Memory) (len : Nat) :=
  (ops p i weight bit len).foldl (Writer.store 0) a

theorem slotEq {start j : Nat} (fit : start+j < base32) (i w : Nat) (bit : Bool) :
    slot start i j bit.toNat w =
      (start+j,(i &&& ScanBits.mask (bit && decide (w = j))) % 256) := by
  have address : add32 start j = start+j := Nat.mod_eq_of_lt fit
  cases bit <;> by_cases eq : w = j <;>
    simp only [slot,address,eq,decide_true,decide_false,Bool.and_true,Bool.and_false] <;> rfl

theorem endEq {p : Layout} (ok : p.valid) {i : Nat} (lt : i < p.rows*256) (w : Nat) :
    endpoint p.start p.cap i w = (p.start+p.cap+i/256,w%256) := by
  have bound := ok.1
  have width : CValue.u32 ((Int.ofNat p.start) + (Int.ofNat p.cap)) = p.start+p.cap := by
    unfold CValue.u32
    simp only [Int.ofNat_eq_coe]
    omega
  rw [endpoint,width,add32,Nat.mod_eq_of_lt (by omega)]

theorem advanceEq {w i : Nat} (le : w ≤ i) (lt : i+1 < base32) (bit : Bool) :
    advance w bit.toNat = w + ScanBits.flag bit := by
  unfold advance add32
  change i+1 < 4294967296 at lt
  cases bit <;> simp [ScanBits.flag,Nat.mod_eq_of_lt (show w < 4294967296 by omega),
    Nat.mod_eq_of_lt (show w+1 < 4294967296 by omega)]

theorem order {p : Layout} (ok : p.valid) (i w : Nat) (bit : Bool) :
    (ops p i w bit p.cap).map Prod.fst = (List.range p.cap).map (p.start+·) := by
  rw [ops,List.map_map]
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  have := ok.1
  simp only [Function.comp_apply,slotEq (by unfold base32; omega : p.start+j < base32)]

/-- The guarded update to the first len slots, including the unwritten
    remainder, corresponds to the pair of inner loop invariants in ACSL. -/
theorem scanEq {p : Layout} (ok : p.valid) (i w : Nat) (bit : Bool)
    (a : Memory) (len : Nat) (le : len ≤ p.cap) (j : Nat) :
    (scan p i w bit a len (p.start+j)).val =
      if j < len then (a (p.start+j)).val |||
        ((i &&& ScanBits.mask (bit && decide (w = j))) % 256)
      else (a (p.start+j)).val := by
  induction len with
  | zero => simp [scan,ops]
  | succ n ih =>
    have := ok.1
    have fit : p.start+n < base32 := by unfold base32; omega
    rw [scan,ops,List.range_succ,List.map_append,List.foldl_append,List.map_singleton,
      List.foldl_cons,List.foldl_nil,slotEq fit]
    change (Writer.store 0 (scan p i w bit a n) _ (p.start+j)).val = _
    have eq := Writer.storeVal 0 (p.start+n)
      (i &&& ScanBits.mask (bit && decide (w = n))) (p.start+j) (scan p i w bit a n)
    simp only [Nat.zero_add,Nat.add_left_cancel_iff] at eq
    rw [eq,ih (by omega)]
    by_cases h : j = n
    · subst j; simp
    · simp only [h,↓reduceIte,show j < n+1 ↔ j < n by omega]

theorem scanFrame {p : Layout} (ok : p.valid) (i w : Nat) (bit : Bool)
    (a : Memory) (k : Nat) (miss : k < p.start ∨ p.start+p.cap ≤ k) :
    scan p i w bit a p.cap k = a k := by
  apply Writer.unchanged
  rw [order ok]
  intro j hj
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
  have := List.mem_range.mp hx
  omega

#print axioms layouts
#print axioms slotEq
#print axioms endEq
#print axioms advanceEq
#print axioms order
#print axioms scanEq
#print axioms scanFrame
end LatticePost.Reference.CSource.HintLoop
