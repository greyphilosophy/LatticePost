import MemoryLayout
import MemoryCells

/-! WP counts scalar cells. Native offsets include scalar widths and alignment
    gaps. Relate them by object, named member and index, never by a global
    multiplier. The work members include the leaves of the trial struct. -/
namespace LatticePost.Reference.CSource.Typed
open Recovery (Mode layout)
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

def cells (m : Mode) (f : Member) := if isKey f then keyCells m else workCells m
def bytes (m : Mode) (f : Member) := if isKey f then keyBytes m else workBytes m

def width : Member → Nat
  | .key_left => 8
  | .key_pk | .key_tr | .work_prefix | .work_hash | .work_random | .work_stream | .work_sig => 1
  | _ => 4

def atField (m : Mode) (p : Addr) (f : Member) := shift p (member m f).cell
def atIndex (m : Mode) (p : Addr) (f : Member) (i : Nat) := shift (atField m p f) i
def native (m : Mode) (f : Member) (i : Nat) := (member m f).offset + i * width f

theorem extents (m : Mode) (f : Member) :
    let s := member m f
    0 < s.count ∧ 0 < width f ∧ s.stride = width f ∧ s.offset % width f = 0 ∧
    s.cell + s.count ≤ cells m f ∧ s.offset + s.count * width f ≤ bytes m f := by
  cases m <;> cases f <;> decide

private def fields : List Member :=
  [.key_left,.key_pk,.key_tr,.key_root,.key_a,.key_s1,.key_s2,.key_t0,
   .work_prefix,.work_hash,.work_lo,.work_random,.work_stream,.work_sig,.work_offsets,
   .work_visits,.work_z,.work_r,.work_v,.work_y,.work_w,.work_c,.work_tmp]

private theorem listed (f : Member) : f ∈ fields := by cases f <;> decide

private def pairOK (m : Mode) (f g : Member) : Bool :=
  let a := member m f
  let b := member m g
  decide (isKey f = isKey g → f ≠ g →
    (a.cell + a.count ≤ b.cell ∧ a.offset + a.count * width f ≤ b.offset) ∨
    (b.cell + b.count ≤ a.cell ∧ b.offset + b.count * width g ≤ a.offset))

private theorem allPairs (m : Mode) :
    (fields.all fun f => fields.all (pairOK m f)) = true := by
  cases m <;> decide +kernel

theorem separate (m : Mode) (p : Addr) (f g : Member)
    (owner : isKey f = isKey g) (diff : f ≠ g) :
    separated (atField m p f) (member m f).count (atField m p g) (member m g).count ∧
    (native m f (member m f).count ≤ native m g 0 ∨
     native m g (member m g).count ≤ native m f 0) := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (allPairs m) f (listed f)) g (listed g)
  simp only [pairOK,decide_eq_true_eq] at ok
  specialize ok owner diff
  simp only [atField,shift,separated,native,Nat.zero_mul,Nat.add_zero]
  omega

theorem index (m : Mode) (f : Member) (t : Alloc) (p : Addr)
    (live : valid_rw t p (cells m f)) (i : Nat) (bound : i < (member m f).count) :
    valid_rw t (atIndex m p f i) 1 ∧ valid_rd t (atIndex m p f i) 1 ∧
    native m f i + width f ≤ bytes m f := by
  obtain ⟨_,_,_,_,endCell,endByte⟩ := extents m f
  have field := (subrange live _ _ endCell).2.1
  have valid := (subrange field i 1 bound).2
  have mul := Nat.mul_le_mul_right (width f) bound
  rw [Nat.succ_mul] at mul
  exact ⟨valid.1,valid.2,by unfold native; omega⟩

theorem siblings {m : Mode} {p : Addr} {a b : Chunk} {f g : Member}
    (owner : isKey f = isKey g) (diff : f ≠ g)
    (write : Frame a b (atField m p f) (member m f).count) :
    ∀ i : Fin (member m g).count, b (atIndex m p g i) = a (atIndex m p g i) :=
  fun i => frameIff.mp write _ (disjoint (flip (separate m p f g owner diff).1)
    (i := i.val) (k := 1) i.isLt)

theorem sameMember (m : Mode) (p : Addr) (f : Member) (i j : Nat) :
    atIndex m p f i = atIndex m p f j ↔ native m f i = native m f j := by
  have pos := (extents m f).2.1
  simp only [atIndex,shift,Addr.mk.injEq,true_and,Int.add_right_inj,Int.ofNat_inj,
    native,Nat.add_left_cancel_iff]
  exact ⟨fun h => by rw [h],fun h => Nat.eq_of_mul_eq_mul_right pos h⟩

theorem parameters (m : Mode) :
    (member m .key_pk).count = (layout m).publicBytes ∧
    (member m .work_sig).count = (layout m).signatureBytes ∧
    (member m .key_left).count = 1 ∧ (member m .key_left).cell = 0 ∧
    (member m .key_pk).cell = 1 ∧ (member m .key_pk).offset = 8 ∧
    (member m .work_hash).count = 64 + 768 ∧
    (member m .work_random).count = 4*((layout m).count + 45) := by
  cases m <;> decide

theorem prefixSpace (m : Mode) (i : Wire.ProfileId) :
    66 + (layout m).head + Recovery.capacity m i ≤ (member m .work_prefix).count := by
  cases m <;> revert i <;> decide +kernel

#print axioms extents
#print axioms separate
#print axioms index
#print axioms siblings
#print axioms sameMember
#print axioms parameters
#print axioms prefixSpace
end LatticePost.Reference.CSource.Typed
