import MemoryCells

/-! Constructive byte updates and uniqueness. The same block can hold
    multiple adjacent slices. An empty update changes no cell. -/
namespace LatticePost.Reference.CSource.Typed
open Recovery (Buffer zeros)
open Stream (Byte)

def write (a : Chunk) (p : Addr) (xs : Buffer) : Chunk := fun q =>
  if q.base = p.base ∧ p.offset ≤ q.offset then
    match xs[(q.offset - p.offset).toNat]? with
    | some b => b.val
    | none => a q
  else a q

theorem writeAt (a : Chunk) (p : Addr) (xs : Buffer) (i : Nat) (lt : i < xs.length) :
    write a p xs (shift p i) = (xs[i].val : Int) := by
  simp [write,shift,show p.offset ≤ p.offset + (i : Int) by omega,
    show p.offset + (i : Int) - p.offset = i by omega,List.getElem?_eq_getElem lt]

theorem writeFrame (a : Chunk) (p : Addr) (xs : Buffer) :
    Frame a (write a p xs) p xs.length := by
  refine frameIff.mpr ?_
  intro q sep
  unfold separated at sep
  unfold write
  split
  · rw [List.getElem?_eq_none (by omega)]
  · rfl

theorem writeTyped {a : Chunk} (typed : is_uint8_chunk a) (p : Addr) (xs : Buffer) :
    is_uint8_chunk (write a p xs) := by
  intro q
  unfold write
  split
  · split
    · rename_i v _
      have := v.isLt
      unfold is_uint8
      omega
    · exact typed _
  · exact typed _

theorem readWrite (a : Chunk) (p : Addr) (xs : Buffer) :
    read (write a p xs) p xs.length = xs := by
  apply List.ext_getElem (readLength ..)
  intro i h k
  simp only [read,List.getElem_ofFn]
  apply Fin.ext
  change (write a p xs (shift p i)).toNat % 256 = _
  rw [writeAt a p xs i k,Int.toNat_natCast,Nat.mod_eq_of_lt xs[i].isLt]

theorem addressCases (p q : Addr) (n : Nat) :
    separated q 1 p n ∨ ∃ i : Fin n, q = shift p i.val := by
  by_cases sep : separated q 1 p n
  · exact .inl sep
  unfold separated at sep
  have same : q.base = p.base := by omega
  have add : q.offset = p.offset + ((q.offset-p.offset).toNat : Int) := by omega
  refine .inr ⟨⟨(q.offset-p.offset).toNat,by omega⟩,?_⟩
  obtain ⟨b,o⟩ := q
  simp only [shift,Addr.mk.injEq]
  exact ⟨same,add⟩

theorem unique {a b : Chunk} {p : Addr} {n : Nat}
    (typed : is_uint8_chunk b) (fr : Frame a b p n) :
    b = write a p (read b p n) := by
  funext q
  rcases addressCases p q n with sep|⟨i,rfl⟩
  · have h := writeFrame a p (read b p n)
    rw [readLength] at h
    exact (frameIff.mp fr q sep).trans (frameIff.mp h q sep).symm
  · rw [writeAt a p _ i.val (by simp)]
    simp only [read,List.getElem_ofFn]
    exact (exactByte typed _).symm

theorem dropRead (a : Chunk) (p : Addr) (n k : Nat) :
    (read a p (k+n)).drop k = read a (shift p k) n := by
  apply List.ext_getElem (by simp)
  intro i h g
  simp only [read,List.getElem_drop,List.getElem_ofFn,view,line,shiftShift,Int.natCast_add]

theorem clearBytes {t : Alloc} {p : Addr} {n : Nat} (live : valid_rw t p n) (a : Chunk) :
    Clear t a (write a p (zeros n)) p n := by
  have size : (zeros n).length = n := List.length_replicate
  refine ⟨live,by simpa only [size] using writeFrame a p (zeros n),?_⟩
  intro i lo hi
  rw [← Int.toNat_of_nonneg lo,writeAt a p _ i.toNat (by omega)]
  simp [zeros]

theorem copyBytes {t : Alloc} {p q : Addr} {n : Nat} {a : Chunk}
    (typed : is_uint8_chunk a) (live : valid_rw t p n) (src : valid_rd t q n)
    (sep : separated p n q n) :
    Copy t a (write a p (read a q n)) p q n := by
  have fr := writeFrame a p (read a q n)
  rw [readLength] at fr
  refine ⟨live,src,sep,fr,?_⟩
  intro i lo hi
  rw [← Int.toNat_of_nonneg lo,writeAt a p _ i.toNat (by simp;omega)]
  rw [frameIff.mp fr _ (disjoint (flip sep) (i := i.toNat) (k := 1) (by omega))]
  simp only [read,List.getElem_ofFn]
  exact exactByte typed _

#print axioms writeTyped
#print axioms readWrite
#print axioms unique
#print axioms dropRead
#print axioms clearBytes
#print axioms copyBytes
end LatticePost.Reference.CSource.Typed
