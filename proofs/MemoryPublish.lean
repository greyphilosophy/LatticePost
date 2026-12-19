import MemoryRecovery

/-! The verifier reads the frame before the working storage is cleansed.
    Derive all observer equalities from a single copy and the subsequent
    cleanup footprint. No value is demanded from a cleansed frame. -/
namespace LatticePost.Reference.CSource.Typed
open Recovery (layout)
set_option maxHeartbeats 900000

theorem copyBeforeCleanup {t : Alloc} {a b c : Chunk} {d p : Addr} {n k total : Nat}
    (copy : Copy t a b d (shift p k) n)
    (cleanup : Frame b c p total) (apart : separated d n p total) :
    ∀ j : Fin n, c (shift d j.val) = a (shift p (k+j.val : Nat)) := by
  intro j
  rw [frameIff.mp cleanup _ (disjoint apart (i := j.val) (k := 1) j.isLt),
    copy.equal j.val (by omega) (by omega),
    frameIff.mp copy.frame _ (disjoint (flip copy.separate) (i := j.val) (k := 1) j.isLt),
    shiftShift,Int.natCast_add]

/-- The caller-visible chunk excludes the local frame. The actual verifier
    input is supplied at the copy site. On failure use the public zero
    postcondition, including the early exits that do not allocate a frame. -/
theorem recoverFromCopy {x : Request} {e : Recovery.Provider} {a b : Chunk} {t : Alloc}
    (typed : is_uint8_chunk b) (absent : x.dst.present = false → b = a)
    (fr : Frame a b x.dst.ptr x.dst.len)
    (failed : x.dst.present = true → (x.run e a).status ≠ 1 → Clear t a b x.dst.ptr x.dst.len)
    (passes : x.dst.present = true → (x.run e a).status = 1 →
      ∃ (v copied : Chunk) (p : Addr) (total : Nat),
        verified (x.run e a).calls = read v p ((layout x.mode).head + x.dst.len) ∧
        (layout x.mode).head + x.dst.len ≤ total ∧
        Copy t v copied x.dst.ptr (shift p (layout x.mode).head) x.dst.len ∧
        Frame copied b p total ∧ separated x.dst.ptr x.dst.len p total) :
    b = recoverHeap x e a := by
  apply externalEq
  refine ⟨typed,absent,fr,?_,?_⟩
  · intro live bad j
    exact (failed live bad).zero j.val (by omega) (by omega)
  · intro live ok
    obtain ⟨v,c,p,total,hit,_,copy,cleanup,sep⟩ := passes live ok
    exact ⟨v,p,hit,copyBeforeCleanup copy cleanup sep⟩

#print axioms copyBeforeCleanup
#print axioms recoverFromCopy
end LatticePost.Reference.CSource.Typed
