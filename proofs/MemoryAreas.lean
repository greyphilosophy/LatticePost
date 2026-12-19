import MemoryWriter

/-! Instantiate the two put_field loops using the tracked dimensions of
    the C callers. The zero premise is only about the bytes to be packed. -/
namespace LatticePost.Reference.CSource.Typed
open Recovery (Mode)

inductive Area | response | commitment

structure Region where
  field : Member
  skip : Nat
  count : Nat
  bits : Nat
  size : Nat

def region : Mode → Area → Region
  | .small, .response => ⟨.work_sig,Writer.M44.SEED,Writer.M44.Z,Writer.M44.Z_BITS,Writer.M44.Z_BYTES⟩
  | .large, .response => ⟨.work_sig,Writer.M65.SEED,Writer.M65.Z,Writer.M65.Z_BITS,Writer.M65.Z_BYTES⟩
  | .small, .commitment => ⟨.work_hash,64,Writer.M44.W,Writer.M44.HIGH_BITS,Writer.M44.HIGH_BYTES⟩
  | .large, .commitment => ⟨.work_hash,64,Writer.M65.W,Writer.M65.HIGH_BITS,Writer.M65.HIGH_BYTES⟩

theorem dimensions (m : Mode) (which : Area) :
    let r := region m which
    isKey r.field = false ∧ width r.field = 1 ∧
    r.skip + r.size ≤ (member m r.field).count ∧ Bits.supported r.bits ∧
    r.count * r.bits = 8*r.size ∧ 8*r.size < 2^32 := by
  cases m <;> cases which <;> simp only [Bits.supported] <;> decide

def destination (m : Mode) (which : Area) (w : Addr) :=
  let r := region m which
  shift (atField m w r.field) r.skip

theorem atWorkspace (m : Mode) (which : Area) (t : Alloc) (w : Addr)
    (live : valid_rw t w (workCells m)) (z b : Chunk)
    (xs : Fin (region m which).count → Nat)
    (zero : ∀ j : Fin (region m which).size, z (shift (destination m which w) j.val) = 0)
    (writes : Puts (destination m which w) (region m which).bits xs 0 z b) :
    let r := region m which
    let p := destination m which w
    view b p r.size = Wire.octets r.size (Writer.digits r.bits xs) ∧
    (∀ i : Fin r.count, fieldRead (Bits.read (view b p r.size)) i.val r.bits = xs i % 2^r.bits) ∧
    (∀ i : Fin r.count, valid_rw t (shift p (start i.val r.bits)) (span i.val r.bits)) ∧
    Frame z b p r.size ∧
    read b (atField m w r.field) r.skip = read z (atField m w r.field) r.skip ∧
    ∀ (ys : Fin r.count → Nat) a, addresses p r.bits xs z = addresses p r.bits ys a := by
  let r := region m which
  obtain ⟨work,_,fits,ok,eq,small⟩ := dimensions m which
  have endCell := (extents m r.field).2.2.2.2.1
  change isKey r.field = false at work
  simp only [cells,work,Bool.false_eq_true,if_false] at endCell
  have valid := (subrange live _ _ endCell).2.1
  have range : valid_rw t (destination m which w) r.size :=
    (subrange valid _ _ fits).2.1
  obtain ⟨out,back,bounds,fr⟩ := packed ok (Nat.le_of_eq eq) small range zero writes
  refine ⟨out,back,bounds,fr,fr.preserve ?_,fun ys a => paired _ _ _ ys _ a⟩
  simp only [destination,shift,separated,atField]
  omega

#print axioms dimensions
#print axioms atWorkspace
end LatticePost.Reference.CSource.Typed
