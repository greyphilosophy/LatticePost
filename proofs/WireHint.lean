import WireResponse

/-! Canonical sparse hints with six cumulative byte counts and zero padding. -/
namespace LatticePost.Wire
open Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

def marked (h : Hint) (i : Nat) : Bool := if ok : i < 1536 then h ⟨i,ok⟩ else false

def pool (h : Hint) (n : Nat) : List Byte :=
  ((List.range (n*256)).filter (marked h)).map (Fin.ofNat 256)

def row (h : Hint) (n : Nat) : List Byte :=
  (((List.range 256).map (fun j => n*256+j)).filter (marked h)).map (Fin.ofNat 256)

theorem nextRow (h : Hint) (n : Nat) : pool h (n+1) = pool h n ++ row h n := by
  rw [pool,Nat.succ_mul,List.range_add,List.filter_append,List.map_append]
  rfl

theorem includes (h : Hint) {i j : Nat} (le : i ≤ j) :
    ∃ rest, pool h j = pool h i ++ rest := by
  induction le with
  | refl => exact ⟨[],(List.append_nil _).symm⟩
  | @step j _ ih =>
    obtain ⟨rest,eq⟩ := ih
    exact ⟨rest ++ row h j, by rw [nextRow,eq,List.append_assoc]⟩

theorem rowMem (h : Hint) (k : Fin 1536) :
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

theorem weight (h : Hint) :
    (pool h 6).length = (digits 1536).xs.countP h := by
  have eq : marked h ∘ (Fin.val : Fin 1536 → Nat) = h := by
    funext i; simp [marked]
  have count (n : Nat) (p : Nat → Bool) :
      ((List.range n).filter p).length = (digits n).xs.countP (p ∘ Fin.val) := by
    rw [← List.countP_eq_length_filter,← allValues,List.countP_map]
    rfl
  rw [pool,List.length_map,count,show 6*256 = 1536 by decide,eq]

def endpoints (h : Hint) : Bytes 6 :=
  fun i => Fin.ofNat 256 (pool h (i.val+1)).length

def packHint (h : Hint) : List Byte :=
  pool h 6 ++ List.replicate (55-(pool h 6).length) 0 ++ List.ofFn (endpoints h)

def stopAt (xs : List Byte) : Nat → Nat
  | 0 => 0
  | n+1 => ((xs.drop 55).getD n 0).val

def readRow (xs : List Byte) (n : Nat) : List Byte :=
  (xs.drop (stopAt xs n)).take (stopAt xs (n+1) - stopAt xs n)

def unpackHint (xs : List Byte) : Hint :=
  fun k => (readRow xs (k.val/256)).contains (Fin.ofNat 256 k.val)

variable (h : Hint) (ok : (pool h 6).length ≤ 55)
include ok

theorem hintSize : (packHint h).length = 61 := by
  simp only [packHint,List.length_append,List.length_replicate,List.length_ofFn]; omega

theorem stopRound (n : Nat) (hn : n ≤ 6) : stopAt (packHint h) n = (pool h n).length := by
  cases n with
  | zero => rfl
  | succ n =>
    have pad : (pool h 6 ++ List.replicate (55-(pool h 6).length) (0 : Byte)).length = 55 := by
      rw [List.length_append,List.length_replicate]; omega
    have fit : (pool h (n+1)).length < 256 := by
      obtain ⟨_,eq⟩ := includes h hn
      rw [eq,List.length_append] at ok; omega
    have hi : n < (List.ofFn (endpoints h)).length := by rw [List.length_ofFn]; omega
    simp only [stopAt,packHint,List.drop_left' pad,List.getD,List.getElem?_eq_getElem hi,
      List.getElem_ofFn,Option.getD_some,endpoints,Fin.ofNat,Nat.mod_eq_of_lt fit]

theorem readRound (n : Nat) (hn : n < 6) : readRow (packHint h) n = row h n := by
  rw [readRow,stopRound h ok n (by omega),stopRound h ok (n+1) hn]
  obtain ⟨rest,eq⟩ := includes h (show n+1 ≤ 6 from hn)
  have ext : ∃ suff, packHint h = (pool h n ++ row h n) ++ suff := by
    unfold packHint
    rw [eq,nextRow]
    simp only [List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨_,a⟩ := ext
  rw [a,nextRow,List.length_append,Nat.add_sub_cancel_left,List.append_assoc,List.drop_left,
    List.take_left]

theorem hintRound : unpackHint (packHint h) = h := by
  funext i
  rw [unpackHint,readRound h ok _ (by omega)]
  exact Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans (rowMem h i))

#print axioms rowMem
#print axioms weight
#print axioms hintSize
#print axioms stopRound
#print axioms readRound
#print axioms hintRound
end
end LatticePost.Wire
