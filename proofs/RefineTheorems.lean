import RefineRelation
import RefineReuse

/-! Main results for both modes. Every prefix has a typed execution, and
    every execution meeting the individual operation clauses agrees with
    Lean. The cleanup witness may be any typed chunk. -/
namespace LatticePost.Reference.CSource.Refine
open Typed
open Recovery (Mode Provider)

def Prefixes (t : Alloc) (u a : Chunk) (ops : Log) : Prop :=
  ∀ pre rest, ops = pre ++ rest → ∀ b, Runs t u a pre b ↔ b = replay u a pre

variable {t : Alloc} {u a : Chunk} {x : Request} {st lab : Addr}

theorem recoveryPrefixes (e : Provider) (typed : is_uint8_chunk a) (clean : is_uint8_chunk u)
    (args : Live t x) (loc : Locals t a x st lab) :
    let ops := trace x st lab e a
    Prefixes t u a ops ∧ ∀ b, Runs t u a ops b →
      x.dst.peek b = (x.run e a).output ∧ x.pk.peek b = x.pk.peek a ∧ x.sig.peek b = x.sig.peek a ∧
      (∀ q, separated q 1 st (total x.mode) → b q = recoverHeap x e a q) := by
  obtain ⟨ok,_,out⟩ := recoveryRefines e typed clean args loc
  refine ⟨prefixEq typed clean ok,?_⟩
  intro b run
  rw [((runsEq typed clean).mp run).2]
  exact out

theorem nestedPrefixes {m : Mode} {key work : Addr} (i : Wire.ProfileId) (e : Provider)
    (typed : is_uint8_chunk a) (clean : is_uint8_chunk u)
    (k : valid_rw t key (keyCells m)) (w : valid_rw t work (workCells m))
    (apart : separated key (keyCells m) work (workCells m))
    (loc : Locals t a (nested m i key work) st lab) :
    Prefixes t u a (trace (nested m i key work) st lab e a) :=
  (recoveryPrefixes e typed clean (nestedLive i k w apart) loc).1

theorem writerPrefixes (m : Mode) (which : Area) {w : Addr}
    (xs : Fin (region m which).count → Nat) (typed : is_uint8_chunk a) (clean : is_uint8_chunk u)
    (live : valid_rw t w (workCells m)) :
    let r := region m which
    let ops := writerOps m which w xs
    let q := destination m which w
    Prefixes t u a ops ∧ ∀ b, Runs t u a ops b →
      Frame a b q (clearCount m which) ∧
      view b q r.size = Wire.octets r.size (Writer.digits r.bits xs) ∧
      (∀ i : Fin r.count, fieldRead (Bits.read (view b q r.size)) i.val r.bits = xs i % 2^r.bits) ∧
      read b (atField m w r.field) r.skip = read a (atField m w r.field) r.skip := by
  obtain ⟨ok,out⟩ := writerRefines m which xs typed clean live
  refine ⟨prefixEq typed clean ok,?_⟩
  intro b run
  rw [((runsEq typed clean).mp run).2]
  exact out

/-- The chosen values affect the data in the two packing loops. The
    complete ordered byte access list, including the suffix zeroing loop,
    depends only on public layout and workspace position. -/
theorem pairedWriters (m : Mode) (which : Area) (w : Addr)
    (xs ys : Fin (region m which).count → Nat) :
    accesses (writerOps m which w xs) = accesses (writerOps m which w ys) := by
  simp only [writerOps,accessesAppend]
  rw [sameAccesses _ _ _ xs ys (fun _ => 0) (fun _ => 0)]

/-- Identical public buffers at entry and the same provider give the
    identical recovery log, regardless of prior workspace contents. -/
theorem pairedRecovery (x : Request) (st lab : Addr) (e : Provider) (a b : Chunk)
    (key : x.pk.peek a = x.pk.peek b) (sig : x.sig.peek a = x.sig.peek b) :
    trace x st lab e a = trace x st lab e b := by
  simp only [trace,key,sig]

#print axioms recoveryPrefixes
#print axioms nestedPrefixes
#print axioms writerPrefixes
#print axioms pairedWriters
#print axioms pairedRecovery
end LatticePost.Reference.CSource.Refine
