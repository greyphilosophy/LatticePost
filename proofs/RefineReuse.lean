import RefineRecovery
import MemoryReuse

/-! The real nested call in lp_sign. Its output reuses the workspace
    prefix, in the same object as the candidate signature. -/
namespace LatticePost.Reference.CSource.Refine
open Typed Recovery
open Wire (ProfileId)
set_option maxHeartbeats 1500000

variable {m : Mode} {key work st lab : Addr} {t : Alloc} {a u : Chunk}

theorem nestedLive (i : ProfileId)
    (k : valid_rw t key (keyCells m)) (w : valid_rw t work (workCells m))
    (apart : separated key (keyCells m) work (workCells m)) :
    Live t (nested m i key work) := by
  obtain ⟨pk,sig,out,_,ksep,ssep⟩ := nestedRanges i k w apart
  exact ⟨fun _ => pk,fun _ => sig,fun _ => out,ksep,ssep⟩

theorem reuseRefines (i : ProfileId) (e : Provider)
    (typed : is_uint8_chunk a) (clean : is_uint8_chunk u)
    (k : valid_rw t key (keyCells m)) (w : valid_rw t work (workCells m))
    (apart : separated key (keyCells m) work (workCells m))
    (loc : Locals t a (nested m i key work) st lab) :
    let x := nested m i key work
    let pk := read a x.pk.ptr x.pk.len
    let sig := read a x.sig.ptr x.sig.len
    let ops := trace x st lab e a
    let b := replay u a ops
    let r := Control.call m e i pk sig
    Safe t u a ops ∧ x.run e a = r ∧ read b x.pk.ptr x.pk.len = pk ∧
      read b x.sig.ptr x.sig.len = sig ∧ some (read b x.dst.ptr x.dst.len) = r.output ∧
      (r.status ≠ 1 → read b x.dst.ptr x.dst.len = zeros x.dst.len) ∧
      ∀ msg : Seeded.Bytes (capacity m i), Guarantee m i pk sig msg →
        Caller.permits m i msg pk sig e → read b x.dst.ptr x.dst.len = List.ofFn msg := by
  obtain ⟨ok,fr⟩ := recoverySafe e typed clean (nestedLive i k w apart) loc
  dsimp only
  rw [fr.preserve (flip loc.dst),fr.preserve (flip loc.key),fr.preserve (flip loc.sig)]
  exact ⟨ok,reuse i e a typed k w apart⟩

#print axioms nestedLive
#print axioms reuseRefines
end LatticePost.Reference.CSource.Refine
