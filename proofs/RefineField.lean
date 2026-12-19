import RefineSource

/-! Conditional reads use the exact C byte indices, even when fields
    share a byte. No padding read is needed at the end of the packet. -/
namespace LatticePost.Reference.CSource.Refine
open Typed CValue
open Seeded (Bytes)
open Recovery (Mode layout)
set_option maxHeartbeats 900000

theorem indicesEq {bits i : Nat} (ok : Bits.supported bits) (fit : i*bits < 2^32) (j : Nat) :
    j ∈ indices i bits ↔ Bits.touches (i*bits) bits j := by
  have bound := (Bits.widthBound ok i).2
  have add : add32 bits (i*bits%8) = i*bits%8+bits := by
    rw [add32,Nat.mod_eq_of_lt (by omega),Nat.add_comm]
  simp only [indices,show mul32 i bits = i*bits from Nat.mod_eq_of_lt fit,Bits.skipEq,
    add,decide_eq_true_eq,Bits.touches,List.mem_append,Nat.add_zero]
  split <;> split <;> simp_all [or_assoc] <;> omega

variable {b n i bits : Nat} {t : Alloc} {a : Chunk} {p : Addr}

def loads (p : Addr) (data : Bytes b) (js : List Nat) : Log :=
  js.map fun j : Nat => .load (shift p j) (Fin.ofNat 256 (Bits.read data j))

theorem loadSafe (u : Chunk) (typed : is_uint8_chunk a) (valid : valid_rd t p b)
    (js : List Nat) (fits : ∀ j ∈ js, j < b) :
    Safe t u a (loads p (view a p b) js) ∧ replay u a (loads p (view a p b) js) = a := by
  induction js with
  | nil => exact ⟨trivial,rfl⟩
  | cons j js ih =>
    have lt := fits j (by simp)
    have tail := ih fun k h => fits k (List.mem_cons_of_mem _ h)
    refine ⟨⟨⟨subRead valid j 1 lt,?_⟩,tail.1⟩,tail.2⟩
    rw [Bits.read,dif_pos lt]
    simp only [view,line,Fin.ofNat,Fin.val_mk,Nat.mod_eq_of_lt (byte a (shift p j)).isLt]
    exact (exactByte typed _).symm

theorem fieldLoads (u : Chunk) (typed : is_uint8_chunk a) (valid : valid_rd t p b)
    (allowed : Bits.supported bits) (len : n*bits ≤ 8*b) (size : n*bits < 2^32) (i : Fin n) :
    let xs := view a p b
    let ops := loads p xs (indices i.val bits)
    Safe t u a ops ∧ replay u a ops = a ∧
    fieldRead (fun j => (a (shift p j)).toNat) i.val bits = fieldRead (Bits.read xs) i.val bits := by
  have fit := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right bits (Nat.le_of_lt i.isLt)) size
  have safe := loadSafe u typed valid (indices i.val bits)
    (fun j hit => Bits.fieldBound allowed len i j ((indicesEq allowed fit j).mp hit))
  refine ⟨safe.1,safe.2,?_⟩
  rw [fieldEq allowed fit,fieldEq allowed fit]
  apply Bits.windowEq
  intro j hit
  rw [Bits.read,dif_pos (Bits.fieldBound allowed len i j hit)]
  exact (congrArg Int.toNat (exactByte typed (shift p j))).symm.trans (by simp [view,line])

def count (m : Mode) := (layout m).count * (layout m).bits / 8

theorem area (m : Mode) : Bits.supported (layout m).bits ∧
    (layout m).count * (layout m).bits = 8 * count m ∧
    (layout m).count * (layout m).bits < 2^32 ∧
    (layout m).seed + count m ≤ (layout m).signatureBytes := by
  cases m <;> unfold Bits.supported <;> decide

theorem frontView (a : Chunk) (p : Addr) (skip n b : Nat) (fits : skip+b ≤ n) :
    Wire.front b ((read a p n).drop skip) = view a (shift p skip) b := by
  funext i
  have h : i.val < ((read a p n).drop skip).length := by simp; omega
  simp only [Wire.front,List.getElem?_toArray,List.getElem?_eq_getElem h,
    Option.getD_some,List.getElem_drop]
  simp only [Typed.read,List.getElem_ofFn,view,line,shiftShift,Int.natCast_add]

#print axioms indicesEq
#print axioms fieldLoads
#print axioms area
#print axioms frontView
end LatticePost.Reference.CSource.Refine
