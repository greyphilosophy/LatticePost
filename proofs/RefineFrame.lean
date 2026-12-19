import RefineDecode

/-! The local input array, its header and its decoded body share a single
    allocation. The header includes the C label's terminating NUL. -/
namespace LatticePost.Reference.CSource.Refine
open Typed Recovery
open Stream (Byte)
open Wire (ProfileId)
set_option maxHeartbeats 1400000

structure Sites where
  st : Addr
  lab : Addr
  key : Addr
  sig : Addr
  dst : Addr

def total (m : Mode) := (layout m).head + maximum m

def header (m : Mode) (t : Byte) (h : Sites) : Log :=
  let n := (layout m).label.length
  [.copy h.st h.lab n,.store (shift h.st n) t,lookup m t]

def prepare (m : Mode) (i : ProfileId) (h : Sites) (xs : Buffer) : Log :=
  header m (Wire.code i) h ++ decodeOps m i h.sig (shift h.st (layout m).head) xs

theorem fits (m : Mode) (i : ProfileId) :
    (layout m).head + capacity m i ≤ total m := by
  cases m <;> revert i <;> decide +kernel

theorem splitRead (a : Chunk) (p : Addr) (n k : Nat) :
    read a p (n+k) = read a p n ++ read a (shift p n) k := by
  have left : (read a p (n+k)).take n = read a p n := by
    apply List.ext_getElem (by simp)
    intro i h g
    simp only [Typed.read,List.getElem_take,List.getElem_ofFn,view]
  rw [← List.take_append_drop n (read a p (n+k)),left,dropRead]

theorem prefixFrame {a b : Chunk} {p : Addr} {k n : Nat} (h : Frame a b p k)
    (lt : k ≤ n) : Frame a b p n := by
  apply subFrame (j := 0) (k := k)
  · simpa using h
  · omega

theorem prefixRange {p q : Addr} {k n b : Nat} (h : separated p n q b)
    (lt : k ≤ n) : separated p k q b := by
  simpa using disjoint h (i := 0) (k := k) (by omega)

theorem adjacent (p : Addr) (n k : Nat) : separated p n (shift p n) k :=
  Or.inr (Or.inr (Or.inr (Or.inr (Int.le_refl _))))

theorem startRange {t : Alloc} {p : Addr} {k n : Nat} (h : valid_rw t p n)
    (lt : k ≤ n) : valid_rw t p k ∧ valid_rd t p k := by
  simpa using (subrange h 0 k (by omega)).2

variable {t : Alloc} {a u : Chunk} {m : Mode} {h : Sites}

structure Workspace (t : Alloc) (m : Mode) (h : Sites) : Prop where
  stack : valid_rw t h.st (total m)
  label : valid_rd t h.lab (layout m).label.length
  sig : valid_rd t h.sig (layout m).signatureBytes
  labSep : separated h.st (total m) h.lab (layout m).label.length
  sigSep : separated h.st (total m) h.sig (layout m).signatureBytes

theorem headerSafe (tag : Byte) (u : Chunk) (w : Workspace t m h)
    (label : read a h.lab (layout m).label.length = (layout m).label) :
    let last := replay u a (header m tag h)
    Safe t u a (header m tag h) ∧ Frame a last h.st (total m) ∧
      read last h.st (layout m).head = (layout m).label ++ [tag] := by
  let n := (layout m).label.length
  let start := write a h.st (layout m).label
  let last := write start (shift h.st n) [tag]
  have bound : n+1 ≤ total m := by rw [show n+1 = _ from (labelLengths m).1]; exact Nat.le_add_right ..
  have live := (startRange w.stack (k := n) (by omega)).1
  have tagLive := (subrange w.stack n 1 bound).2.1
  have first : Frame a start h.st n := writeFrame a h.st (layout m).label
  have next : Frame start last (shift h.st n) 1 := singleFrame start _ tag
  have out : read last h.st (layout m).head = (layout m).label ++ [tag] := by
    rw [← (labelLengths m).1,splitRead,next.preserve (adjacent _ _ _)]
    exact congr (congrArg List.append (readWrite a h.st (layout m).label)) (readWrite start _ [tag])
  simp only [header,Safe,Event.allowed,replay,List.foldl_cons,List.foldl_nil,Event.apply,label]
  exact ⟨⟨⟨live,w.label,prefixRange w.labSep (by omega)⟩,tagLive,lookupAllowed m tag t last,trivial⟩,
    transFrame (prefixFrame first (by omega)) (subFrame next bound),out⟩

theorem prepareSafe (i : ProfileId) (typed : is_uint8_chunk a) (clean : is_uint8_chunk u)
    (w : Workspace t m h) (label : read a h.lab (layout m).label.length = (layout m).label) :
    let xs := read a h.sig (layout m).signatureBytes
    let ops := prepare m i h xs
    let last := replay u a ops
    Safe t u a ops ∧ Frame a last h.st (total m) ∧
      ∀ msg, (Recovery.decode m i xs).1 = some msg →
        read last h.st ((layout m).head + capacity m i) =
          Recovery.frame m (Wire.code i) (List.ofFn msg) := by
  let first := header m (Wire.code i) h
  let start := replay u a first
  have fit := fits m i
  obtain ⟨ok,fr,hd⟩ := headerSafe (Wire.code i) u w label
  have same := fr.preserve (flip w.sigSep)
  have dst := (subrange w.stack _ _ fit).2.1
  obtain ⟨good,frame,body⟩ := decodeSafe i (replayTyped clean typed first) clean dst w.sig
    (flip (disjoint w.sigSep fit))
  simp only [prepare,replayAppend,safeAppend,← same]
  refine ⟨⟨ok,good⟩,transFrame fr (subFrame frame fit),?_⟩
  intro msg eq
  rw [splitRead,frame.preserve (adjacent _ _ _),hd]
  have tail := congrArg List.ofFn (body msg eq)
  rw [show read _ _ _ = _ from tail]
  simp only [Recovery.frame,List.append_assoc,List.cons_append,List.nil_append]

#print axioms fits
#print axioms splitRead
#print axioms headerSafe
#print axioms prepareSafe
end LatticePost.Reference.CSource.Refine
