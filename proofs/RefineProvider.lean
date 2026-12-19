import RefineControl

/-! Verification sees the prepared bytes. Success copies from those same
    addresses. All other routes keep the caller's cleared output. -/
namespace LatticePost.Reference.CSource.Refine
open Typed Recovery
open Wire (ProfileId)
set_option maxHeartbeats 1800000

structure Ready (t : Alloc) (m : Mode) (h : Sites) (n : Nat) : Prop extends Workspace t m h where
  key : valid_rd t h.key (layout m).publicBytes
  dst : valid_rw t h.dst n
  keySep : separated h.st (total m) h.key (layout m).publicBytes
  dstSep : separated h.st (total m) h.dst n

def Finished (t : Alloc) (u a : Chunk) (m : Mode) (h : Sites) (n : Nat) (r : Report) :=
  let ops := tailOps m h n r
  Safe t u a ops ∧ Frame (write a h.dst (r.output.getD [])) (replay u a ops) h.st (total m)

variable {t : Alloc} {a b u : Chunk} {m : Mode} {h : Sites} {n : Nat}

theorem inspect {p : Addr} {xs : Buffer}
    (live : valid_rd t p n) (eq : read a p n = xs) : (Event.inspect p xs).allowed t a := by
  subst xs
  simp only [Event.allowed,readLength,live,and_self]

theorem keep (typed : is_uint8_chunk a) (zero : read a h.dst n = zeros n) :
    Frame (write a h.dst (zeros n)) (scrub a u h.st (total m)) h.st (total m) := by
  rw [← zero,← unique typed (reflFrame a h.dst n)]
  exact scrubFrame _ _ _ _

theorem verifySafe (u : Chunk) (e : Provider) (i : ProfileId) (pk sig : Buffer)
    (msg : Seeded.Bytes (capacity m i)) (ds : List Decision)
    (typed : is_uint8_chunk a) (w : Ready t m h (capacity m i))
    (zero : read a h.dst (capacity m i) = zeros (capacity m i))
    (key : read a h.key (layout m).publicBytes = pk)
    (src : read a h.sig (layout m).signatureBytes = sig)
    (input : read a h.st ((layout m).head + capacity m i) =
      Recovery.frame m (Wire.code i) (List.ofFn msg)) :
    Finished t u a m h (capacity m i)
      (Recovery.verify m e pk sig (Recovery.frame m (Wire.code i) (List.ofFn msg))
        (List.ofFn msg) ds) := by
  have fit := fits m i
  have k := inspect w.key key
  have s := inspect w.sig src
  have f := inspect (startRange w.stack fit).2 input
  have live := (subrange w.stack _ _ fit).2.2
  have sep := flip (disjoint w.dstSep fit)
  have keepZero := keep (u := u) (m := m) typed zero
  have exactCopy : read a (shift h.st (layout m).head) (capacity m i) = List.ofFn msg := by
    rw [← dropRead,input,Typed.body]
  unfold Recovery.verify
  dsimp only
  split
  · split
    · split
      · refine ⟨⟨k,s,f,⟨w.dst,live,sep⟩,w.stack,trivial⟩,?_⟩
        change Frame (write a h.dst (List.ofFn msg))
          (scrub (write a h.dst (read a (shift h.st (layout m).head) (capacity m i)))
            u h.st (total m)) h.st (total m)
        rw [exactCopy]
        exact scrubFrame _ _ _ _
      · rw [List.length_ofFn]
        exact ⟨⟨k,s,f,w.stack,trivial⟩,keepZero⟩
    · rw [List.length_ofFn]
      exact ⟨⟨k,w.stack,trivial⟩,keepZero⟩
  · rw [List.length_ofFn]
    exact ⟨⟨k,w.stack,trivial⟩,keepZero⟩

theorem finishSafe (u : Chunk) (e : Provider) (i : ProfileId) (pk sig : Buffer)
    (typed : is_uint8_chunk a) (w : Ready t m h (capacity m i))
    (zero : read a h.dst (capacity m i) = zeros (capacity m i))
    (key : read a h.key (layout m).publicBytes = pk)
    (src : read a h.sig (layout m).signatureBytes = sig)
    (input : ∀ msg, (Recovery.decode m i sig).1 = some msg →
      read a h.st ((layout m).head + capacity m i) = Recovery.frame m (Wire.code i) (List.ofFn msg)) :
    Finished t u a m h (capacity m i) (Recovery.candidate m i e pk sig) := by
  simp only [Recovery.candidate]
  cases eq : (Recovery.decode m i sig).1 with
  | none => exact ⟨⟨w.stack,trivial⟩,keep typed zero⟩
  | some msg => exact verifySafe u e i pk sig msg _ typed w zero key src (input msg eq)

theorem writeBoth {p q : Addr} (xs : Buffer) (fr : Frame a b p n) :
    Frame (write a q xs) (write b q xs) p n := by
  refine frameIff.mpr fun z sep => ?_
  simp only [write,frameIff.mp fr z sep]

#print axioms verifySafe
#print axioms finishSafe
#print axioms writeBoth
end LatticePost.Reference.CSource.Refine
