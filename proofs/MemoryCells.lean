import MemorySource
import RecoveryCall

/-! Interpret integer chunks at the addresses exported by WP. Byte views
    are total for convenience. Exact reconstruction requires the chunk
    range predicate. Validity is separate from contents and initialization. -/
namespace LatticePost.Reference.CSource.Typed
open Recovery (Buffer zeros)
open Stream (Byte)
open Seeded (Bytes)

abbrev Alloc := Int → Int
abbrev Chunk := Addr → Int

def byte (m : Chunk) (q : Addr) : Byte := Fin.ofNat 256 (m q).toNat
def line (m : Chunk) (p : Addr) (j : Nat) := byte m (shift p j)
def view (m : Chunk) (p : Addr) (n : Nat) : Bytes n := fun j => line m p j.val
def read (m : Chunk) (p : Addr) (n : Nat) : Buffer := List.ofFn (view m p n)

@[simp] theorem readLength (m : Chunk) (p : Addr) (n : Nat) :
    (read m p n).length = n := List.length_ofFn

theorem exactByte {m : Chunk} (typed : is_uint8_chunk m) (q : Addr) :
    ((byte m q).val : Int) = m q := by
  have ⟨lo,hi⟩ := typed q
  change (((m q).toNat % 256 : Nat) : Int) = m q
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem shiftShift (p : Addr) (i j : Int) :
    shift (shift p i) j = shift p (i+j) := by simp [shift,Int.add_assoc]

theorem subrange {t : Alloc} {p : Addr} {n : Nat} (ok : valid_rw t p n)
    (i k : Nat) (fit : i+k ≤ n) :
    included (shift p i) k p n ∧ valid_rw t (shift p i) k ∧ valid_rd t (shift p i) k := by
  simp only [valid_rw,valid_rd,shift,included] at *
  refine ⟨fun _ => ⟨by omega,trivial,by omega,by omega⟩,?_,?_⟩ <;>
    intro pos <;> obtain ⟨a,b,c⟩ := ok (by omega) <;> exact ⟨by omega,by omega,by omega⟩

theorem onePast {t : Alloc} {p : Addr} {n : Nat} (pos : 0 < n)
    (ok : valid_rw t p n) (tight : p.offset+n = t p.base) :
    valid_obj t (shift p n) 1 ∧ ¬ valid_rd t (shift p n) 1 := by
  simp only [valid_rw,valid_obj,valid_rd,shift] at *
  obtain ⟨a,b,c⟩ := ok (by omega)
  exact ⟨fun _ => Or.inr ⟨by omega,by omega,by omega⟩,fun h => by
    have := h (by decide); omega⟩

theorem readonly {t : Alloc} {p : Addr} {n : Nat} (pos : 0 < n)
    (ro : p.base < 0) : ¬ valid_rw t p n := by
  intro h
  have := (h (by omega)).1
  omega

theorem disjoint {p q : Addr} {a b : Nat} (sep : separated p a q b)
    {i k : Nat} (h : i+k ≤ a) : separated (shift p i) k q b := by
  simp only [separated,shift] at *
  omega

theorem flip {p q : Addr} {a b : Int} (h : separated p a q b) : separated q b p a := by
  unfold separated at *
  omega

/-- A frame expressed with the integer-array instance of WP havoc.
    The candidate new chunk may be arbitrary inside the assigned span. -/
def Frame (before after : Chunk) (p : Addr) (n : Nat) :=
  ∀ q, after q = havoc_access after before q p n

theorem frameIff {a b : Chunk} {p : Addr} {n : Nat} :
    Frame a b p n ↔ ∀ q, separated q 1 p n → b q = a q := by
  unfold Frame havoc_access
  constructor
  · intro h q sep; simpa only [if_pos sep] using h q
  · intro h q; split
    · exact h q ‹_›
    · rfl

theorem Frame.preserve {a b : Chunk} {p q : Addr} {n k : Nat}
    (h : Frame a b p n) (sep : separated q k p n) :
    read b q k = read a q k := by
  unfold read
  congr 1
  funext j
  exact congrArg (fun x : Int => Fin.ofNat 256 x.toNat)
    (frameIff.mp h _ (disjoint sep (i := j.val) (k := 1) j.isLt))

/-- C byte contracts, with integer-indexed postconditions. The source in
    the copy postcondition is intentionally read in the post-state. -/
structure Clear (t : Alloc) (a b : Chunk) (d : Addr) (n : Nat) : Prop where
  writable : valid_rw t d n
  frame : Frame a b d n
  zero : ∀ i : Int, 0 ≤ i → i < n → b (shift d i) = 0

structure Copy (t : Alloc) (a b : Chunk) (d s : Addr) (n : Nat) : Prop where
  writable : valid_rw t d n
  readable : valid_rd t s n
  separate : separated d n s n
  frame : Frame a b d n
  equal : ∀ i : Int, 0 ≤ i → i < n → b (shift d i) = b (shift s i)

theorem Clear.output {t : Alloc} {a b : Chunk} {p : Addr} {n : Nat}
    (h : Clear t a b p n) : read b p n = zeros n := by
  have eq : view b p n = fun _ => 0 := by
    funext j
    unfold view line byte
    rw [h.zero _ (by omega) (by omega)]
    rfl
  rw [read,eq,zeros]
  apply List.ext_getElem <;> simp

theorem Copy.output {t : Alloc} {a b : Chunk} {p q : Addr} {n : Nat}
    (h : Copy t a b p q n) : read b p n = read a q n := by
  rw [← h.frame.preserve (flip h.separate)]
  unfold read
  congr 1
  funext j
  exact congrArg (fun x : Int => Fin.ofNat 256 x.toNat) (h.equal j.val (by omega) (by omega))

#print axioms exactByte
#print axioms subrange
#print axioms onePast
#print axioms readonly
#print axioms frameIff
#print axioms Frame.preserve
#print axioms Clear.output
#print axioms Copy.output
end LatticePost.Reference.CSource.Typed
