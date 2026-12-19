import MemoryRecovery

/-! A source-level replay for the byte chunk. Single-byte operations and
    contract-level calls are separate events. A trace is executable only
    if all recorded inputs are the actual values at that point. -/
namespace LatticePost.Reference.CSource.Refine
open Typed
open Recovery (Buffer zeros)
open Stream (Byte)

/-- The immutable uint16 array is separate from WP's mutable byte chunk.
    Its position is an element index, with the reserved 512-radix slot. -/
def slot (tag : Byte) :=
  if radix tag.val = 512 then 33 else radix tag.val / 2

inductive Event
  | lookup (m : Recovery.Mode) (tag : Byte) (index value : Nat)
  | load (p : Addr) (v : Byte)
  | store (p : Addr) (v : Byte)
  | fill (p : Addr) (n : Nat)
  | copy (dst src : Addr) (n : Nat)
  | inspect (p : Addr) (xs : Buffer)
  | cleanse (p : Addr) (n : Nat)
  deriving DecidableEq

abbrev Log := List Event

/-- External cleanup can leave arbitrary contents in its footprint.
    A chosen post-cleanup chunk supplies those contents, never the bytes
    outside the region. -/
def scrub (a other : Chunk) (p : Addr) (n : Nat) : Chunk := fun q =>
  if q.base = p.base ∧ p.offset ≤ q.offset ∧ q.offset < p.offset + n then other q else a q

def Event.allowed (t : Alloc) (a : Chunk) : Event → Prop
  | .lookup m tag i v => i = slot tag ∧ i < 34 ∧ v = Recovery.size m tag.val ∧ v < 2^16
  | .load p v => valid_rd t p 1 ∧ a p = (v.val : Int)
  | .store p _ => valid_rw t p 1
  | .fill p n | .cleanse p n => valid_rw t p n
  | .copy d s n => valid_rw t d n ∧ valid_rd t s n ∧ separated d n s n
  | .inspect p xs => valid_rd t p xs.length ∧ read a p xs.length = xs

def Event.apply (other a : Chunk) : Event → Chunk
  | .lookup .. | .load .. | .inspect .. => a
  | .store p v => write a p [v]
  | .fill p n => write a p (zeros n)
  | .copy d s n => write a d (read a s n)
  | .cleanse p n => scrub a other p n

def lookup (m : Recovery.Mode) (tag : Byte) : Event :=
  .lookup m tag (slot tag) (Recovery.size m tag.val)

theorem lookupAllowed (m : Recovery.Mode) (tag : Byte) (t : Alloc) (a : Chunk) :
    (lookup m tag).allowed t a := by
  refine ⟨rfl,(tagTable tag).2.1,rfl,?_⟩
  rw [Recovery.table]
  cases Wire.profile tag with
  | none => exact (by decide : 0 < 2^16)
  | some i =>
    change Recovery.capacity m i < 2^16
    cases m <;> revert i <;> decide +kernel

def replay (other a : Chunk) (ops : Log) := ops.foldl (Event.apply other) a

def Safe (t : Alloc) (other a : Chunk) : Log → Prop
  | [] => True
  | op :: ops => op.allowed t a ∧ Safe t other (op.apply other a) ops

variable {t : Alloc} {u a b : Chunk} {p : Addr} {n : Nat} {xs ys : Log}

theorem safeAppend : Safe t u a (xs ++ ys) ↔
    Safe t u a xs ∧ Safe t u (replay u a xs) ys := by
  induction xs generalizing a with
  | nil => simp [Safe,replay]
  | cons x xs ih => simp only [List.cons_append,Safe,ih,replay,List.foldl_cons,and_assoc]

theorem replayAppend : replay u a (xs ++ ys) = replay u (replay u a xs) ys :=
  List.foldl_append

theorem stepTyped (clean : is_uint8_chunk u) (typed : is_uint8_chunk a) (x : Event) :
    is_uint8_chunk (x.apply u a) := by
  cases x with
  | lookup | load | inspect => exact typed
  | store | fill | copy => exact writeTyped typed _ _
  | cleanse =>
    intro q
    simp only [Event.apply,scrub]
    split
    · exact clean _
    · exact typed _

theorem replayTyped (clean : is_uint8_chunk u) (typed : is_uint8_chunk a) (ops : Log) :
    is_uint8_chunk (replay u a ops) := by
  induction ops generalizing a with
  | nil => exact typed
  | cons op ops ih => exact ih (stepTyped clean typed op)

/-- Quantify over *every* split at a reached operation. This includes
    repeated addresses and the last action before an early return. -/
theorem allSteps {ops : Log} (hs : Safe t u a ops) (clean : is_uint8_chunk u)
    (typed : is_uint8_chunk a) (pre : Log) (op : Event) (post : Log)
    (split : ops = pre ++ op :: post) :
    let before := replay u a pre
    let after := replay u a (pre ++ [op])
    is_uint8_chunk before ∧ op.allowed t before ∧ after = op.apply u before ∧
    is_uint8_chunk after ∧ Safe t u after post := by
  subst ops
  obtain ⟨ok,tail⟩ := safeAppend.mp hs
  rw [Safe] at tail
  simp only [replayAppend]
  exact ⟨replayTyped clean typed _,tail.1,rfl,replayTyped clean (replayTyped clean typed _) _,tail.2⟩

theorem scrubFrame (a u : Chunk) (p : Addr) (n : Nat) : Frame a (scrub a u p n) p n := by
  refine frameIff.mpr ?_
  intro q sep
  unfold separated at sep
  unfold scrub
  split
  · omega
  · rfl

theorem transFrame {c : Chunk} (x : Frame a b p n) (y : Frame b c p n) : Frame a c p n :=
  frameIff.mpr fun q h => (frameIff.mp y q h).trans (frameIff.mp x q h)

theorem subFrame {j k : Nat} (h : Frame a b (shift p j) k) (fit : j+k ≤ n) : Frame a b p n :=
  frameIff.mpr fun _ sep => frameIff.mp h _ (flip (disjoint (flip sep) fit))

theorem reflFrame (a : Chunk) (p : Addr) (n : Nat) : Frame a a p n :=
  frameIff.mpr fun _ _ => rfl

theorem subRead (h : valid_rd t p n) (j k : Nat) (fit : j+k ≤ n) :
    valid_rd t (shift p j) k := by
  simp only [valid_rd,shift] at *
  intro pos
  obtain ⟨b,x,y⟩ := h (by omega)
  exact ⟨b,by omega,by omega⟩

theorem singleFrame (a : Chunk) (p : Addr) (v : Byte) :
    Frame a (write a p [v]) p 1 := writeFrame a p [v]

@[simp] theorem shiftZero (p : Addr) : shift p 0 = p := by simp [shift]

theorem atStore (a : Chunk) (p : Addr) (v : Byte) :
    write a p [v] p = v.val := by
  simpa using writeAt a p [v] 0 (by simp)

#print axioms lookupAllowed
#print axioms safeAppend
#print axioms allSteps
#print axioms scrubFrame
#print axioms atStore
end LatticePost.Reference.CSource.Refine
