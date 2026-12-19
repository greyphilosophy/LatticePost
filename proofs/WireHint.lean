import WireResponse

/-! Canonical sparse hints. The row count and the positional byte limit
    differ between ML-DSA-44 and ML-DSA-65. Both use 256 entries per row. -/
namespace LatticePost.Wire.Sparse
open Stream PointMass Seeded
abbrev Bits (rows : Nat) := Fin (rows * 256) → Bool
variable {rows : Nat}

def marked (h : Bits rows) (i : Nat) : Bool := if ok : i < (rows * 256) then h ⟨i,ok⟩ else false

def pool (h : Bits rows) (n : Nat) : List Byte :=
  ((List.range (n*256)).filter (marked h)).map (Fin.ofNat 256)

def row (h : Bits rows) (n : Nat) : List Byte :=
  (((List.range 256).map (fun j => n*256+j)).filter (marked h)).map (Fin.ofNat 256)

theorem nextRow (h : Bits rows) (n : Nat) : pool h (n+1) = pool h n ++ row h n := by
  rw [pool,Nat.succ_mul,List.range_add,List.filter_append,List.map_append]
  rfl

theorem includes (h : Bits rows) {i j : Nat} (le : i ≤ j) :
    ∃ rest, pool h j = pool h i ++ rest := by
  induction le with
  | refl => exact ⟨[],(List.append_nil _).symm⟩
  | @step j _ ih =>
    obtain ⟨rest,eq⟩ := ih
    exact ⟨rest ++ row h j, by rw [nextRow,eq,List.append_assoc]⟩

theorem rowMem (h : Bits rows) (k : Fin (rows * 256)) :
    Fin.ofNat 256 k.val ∈ row h (k.val/256) ↔ h k = true := by
  simp only [row,List.mem_map,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨x,⟨⟨j,hj,rfl⟩,hx⟩,eq⟩
    have e := congrArg Fin.val eq
    simp only [Fin.ofNat] at e
    have same : k.val / 256 * 256 + j = k.val := by omega
    rw [same] at hx
    simpa only [marked,dif_pos k.isLt] using hx
  · intro a
    exact ⟨k.val,⟨⟨k.val%256,by omega,by omega⟩,by simp [marked,a]⟩,rfl⟩

theorem allValues (n : Nat) :
    (List.ofFn (id : Fin n → Fin n)).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp only [List.length_map,List.length_ofFn,List.length_range]
  · intro i h h'; simp only [List.getElem_map,List.getElem_ofFn,id,List.getElem_range]

theorem weight (h : Bits rows) :
    (pool h rows).length = (digits (rows * 256)).xs.countP h := by
  have eq : marked h ∘ (Fin.val : Fin (rows * 256) → Nat) = h := by
    funext i; simp [marked]
  have count (n : Nat) (p : Nat → Bool) :
      ((List.range n).filter p).length = (digits n).xs.countP (p ∘ Fin.val) := by
    rw [← List.countP_eq_length_filter,← allValues,List.countP_map]
    rfl
  rw [pool,List.length_map,count,eq]

def endpoints (h : Bits rows) : Bytes rows :=
  fun i => Fin.ofNat 256 (pool h (i.val+1)).length

variable (cap : Nat)

def packHint (h : Bits rows) : List Byte :=
  pool h rows ++ List.replicate (cap-(pool h rows).length) 0 ++ List.ofFn (endpoints h)

def stopAt (xs : List Byte) : Nat → Nat
  | 0 => 0
  | n+1 => ((xs.drop cap).getD n 0).val

def readRow (xs : List Byte) (n : Nat) : List Byte :=
  (xs.drop (stopAt cap xs n)).take (stopAt cap xs (n+1) - stopAt cap xs n)

def unpackHint (xs : List Byte) : Bits rows :=
  fun k => (readRow cap xs (k.val/256)).contains (Fin.ofNat 256 k.val)

variable {cap} (h : Bits rows) (small : cap < 256) (ok : (pool h rows).length ≤ cap)
include ok

theorem hintSize : (packHint cap h).length = cap + rows := by
  simp only [packHint,List.length_append,List.length_replicate,List.length_ofFn]; omega

include small

theorem stopRound (n : Nat) (hn : n ≤ rows) : stopAt cap (packHint cap h) n = (pool h n).length := by
  cases n with
  | zero => rfl
  | succ n =>
    have pad : (pool h rows ++ List.replicate (cap-(pool h rows).length) (0 : Byte)).length = cap := by
      rw [List.length_append,List.length_replicate]; omega
    have fit : (pool h (n+1)).length < 256 := by
      obtain ⟨_,eq⟩ := includes h hn
      rw [eq,List.length_append] at ok; omega
    have hi : n < (List.ofFn (endpoints h)).length := by rw [List.length_ofFn]; omega
    simp only [stopAt,packHint,List.drop_left' pad,List.getD,List.getElem?_eq_getElem hi,
      List.getElem_ofFn,Option.getD_some,endpoints,Fin.ofNat,Nat.mod_eq_of_lt fit]

theorem readRound (n : Nat) (hn : n < rows) : readRow cap (packHint cap h) n = row h n := by
  rw [readRow,stopRound h small ok n (by omega),stopRound h small ok (n+1) hn]
  obtain ⟨rest,eq⟩ := includes h (show n+1 ≤ rows from hn)
  have ext : ∃ suff, packHint cap h = (pool h n ++ row h n) ++ suff := by
    unfold packHint
    rw [eq,nextRow]
    simp only [List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨_,a⟩ := ext
  rw [a,nextRow,List.length_append,Nat.add_sub_cancel_left,List.append_assoc,List.drop_left,
    List.take_left]

theorem hintRound : unpackHint cap (packHint cap h) = h := by
  funext i
  rw [unpackHint,readRound h small ok _ (by omega)]
  exact Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans (rowMem h i))

#print axioms rowMem
#print axioms weight
#print axioms hintSize
#print axioms stopRound
#print axioms readRound
#print axioms hintRound
end LatticePost.Wire.Sparse

namespace LatticePost.Wire
open ClassicalGame Stream
abbrev pool (h : Hint) := Sparse.pool (rows := 6) h
abbrev packHint (h : Hint) := Sparse.packHint (rows := 6) 55 h
abbrev unpackHint (xs : List Byte) : Hint := Sparse.unpackHint (rows := 6) 55 xs
theorem weight (h : Hint) : (pool h 6).length = (PointMass.digits 1536).xs.countP h := Sparse.weight (rows := 6) h
theorem hintSize (h : Hint) (ok : (pool h 6).length ≤ 55) :
    (packHint h).length = 61 := Sparse.hintSize (rows := 6) h ok
theorem hintRound (h : Hint) (ok : (pool h 6).length ≤ 55) :
    unpackHint (packHint h) = h := Sparse.hintRound (rows := 6) h (by decide : 55 < 256) ok
end LatticePost.Wire
