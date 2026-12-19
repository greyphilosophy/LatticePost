import MemorySigning

/-! lp_sign reuses the prefix of a live workspace for lp_recover's output.
    Establish the nested call's buffer obligations from the two parent objects.
    No separation hypothesis between individual workspace fields is needed. -/
namespace LatticePost.Reference.CSource.Typed
open Recovery (Mode layout capacity Provider Buffer)
open Seeded (Bytes)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def nested (m : Mode) (i : Wire.ProfileId) (key work : Addr) : Request :=
  ⟨m,Wire.code i,⟨atField m key .key_pk,(layout m).publicBytes⟩,
    ⟨atField m work .work_sig,(layout m).signatureBytes⟩,
    ⟨atField m work .work_prefix,capacity m i⟩⟩

theorem nestedRanges {m : Mode} {key work : Addr} {t : Alloc} (i : Wire.ProfileId)
    (k : valid_rw t key (keyCells m)) (w : valid_rw t work (workCells m))
    (apart : separated key (keyCells m) work (workCells m)) :
    let x := nested m i key work
    valid_rd t x.pk.ptr x.pk.len ∧ valid_rd t x.sig.ptr x.sig.len ∧
    valid_rw t x.dst.ptr x.dst.len ∧
    separated x.pk.ptr x.pk.len x.sig.ptr x.sig.len ∧
    separated x.pk.ptr x.pk.len x.dst.ptr x.dst.len ∧
    separated x.sig.ptr x.sig.len x.dst.ptr x.dst.len := by
  have pk : (member m .key_pk).cell + (layout m).publicBytes ≤ keyCells m := by
    cases m <;> decide
  have sig : (member m .work_sig).cell + (layout m).signatureBytes ≤ workCells m := by
    cases m <;> decide
  have pre : (member m .work_prefix).cell + capacity m i ≤ workCells m := by
    have endCell : (member m .work_prefix).cell + (member m .work_prefix).count ≤ workCells m :=
      (extents m .work_prefix).2.2.2.2.1
    have := prefixSpace m i
    omega
  have keys := flip (disjoint apart pk)
  refine ⟨(subrange k _ _ pk).2.2,(subrange w _ _ sig).2.2,(subrange w _ _ pre).2.1,
    flip (disjoint keys sig),flip (disjoint keys pre),?_⟩
  have bound : (member m .work_prefix).cell + capacity m i ≤ (member m .work_sig).cell := by
    have between : (member m .work_prefix).cell + (member m .work_prefix).count ≤
        (member m .work_sig).cell := by cases m <;> decide
    have := prefixSpace m i
    omega
  simp only [nested,atField,separated,shift]
  omega

theorem reuse {m : Mode} {key work : Addr} {t : Alloc} (i : Wire.ProfileId) (e : Provider)
    (a : Chunk) (typed : is_uint8_chunk a)
    (k : valid_rw t key (keyCells m)) (w : valid_rw t work (workCells m))
    (apart : separated key (keyCells m) work (workCells m)) :
    let x := nested m i key work
    let pk := read a x.pk.ptr x.pk.len
    let sig := read a x.sig.ptr x.sig.len
    let b := recoverHeap x e a
    let r := Recovery.Control.call m e i pk sig
    x.run e a = r ∧ read b x.pk.ptr x.pk.len = pk ∧ read b x.sig.ptr x.sig.len = sig ∧
    some (read b x.dst.ptr x.dst.len) = r.output ∧
    (r.status ≠ 1 → read b x.dst.ptr x.dst.len = Recovery.zeros x.dst.len) ∧
    ∀ msg : Bytes (capacity m i), Recovery.Guarantee m i pk sig msg →
      Caller.permits m i msg pk sig e → read b x.dst.ptr x.dst.len = List.ofFn msg := by
  let x := nested m i key work
  obtain ⟨pkOK,sigOK,outOK,_,keySep,sigSep⟩ := nestedRanges i k w apart
  have present (p : Slice) (rd : valid_rd t p.ptr p.len) (pos : 0 < p.len) :
      p.present = true := by
    have h := (rd (by omega)).1
    apply decide_eq_true
    intro eq
    rw [eq] at h
    exact h rfl
  have pub : x.pk.present = true := present _ pkOK (by change 0 < (layout m).publicBytes; cases m <;> decide)
  have trial : x.sig.present = true := present _ sigOK (by change 0 < (layout m).signatureBytes; cases m <;> decide)
  have out : x.dst.present = true := by
    apply decide_eq_true
    intro eq
    have positive : 0 < x.dst.len := (Recovery.widths m i).2.2.2
    have valid : valid_rw t x.dst.ptr x.dst.len := outOK
    have h := (valid (by omega)).1
    rw [eq] at h
    exact (Int.lt_irrefl 0) h
  have call : x.run e a = Recovery.Control.call m e i
      (read a x.pk.ptr x.pk.len) (read a x.sig.ptr x.sig.len) := by
    simp only [Request.run,Slice.peek,pub,trial,out,if_true]
    rfl
  have facts := recovery x e a typed keySep sigSep
  simp only [Slice.peek,pub,trial,out,if_true,Option.some.injEq,call] at facts
  refine ⟨call,facts.2.2.1,facts.2.2.2.1,facts.2.1,?_,?_⟩
  · intro no
    exact Option.some.inj (facts.2.1.trans (Recovery.Control.clears _ _ _ _ _ true _ no))
  · intro msg good yes
    have issue := (good.issue e yes.1 yes.2).1
    have report := facts.2.1
    rw [Recovery.Control.call,Recovery.Control.refinement] at report
    unfold Recovery.request at issue
    rw [issue] at report
    exact Option.some.inj report

#print axioms nestedRanges
#print axioms reuse
end LatticePost.Reference.CSource.Typed
