import RefineMask

/-! The prefix written by the response loop and the still-cleared hint
    region are simultaneously visible in the same typed chunk. -/
namespace LatticePost.Reference.CSource.Refine
open Typed
open HintLoop (params)
open Candidate (Vector)
open Recovery (Mode layout)
set_option maxHeartbeats 1600000

theorem shape (m : Mode) :
    (params m).valid ∧ Bits.supported (layout m).bits ∧
    (layout m).count * (layout m).bits = 8*(params m).start ∧
    8*(params m).start < 2^32 ∧
    (layout m).seed + suffixSize (params m) = (member m .work_sig).count := by
  cases m <;> unfold HintLoop.Layout.valid Bits.supported <;> decide

def packPart (m : Mode) (z : Vector m) (q : Addr) (a : Chunk) :=
  packing q (layout m).bits (fun i => Candidate.field m (z i)) 0 (line a q)

variable {t : Alloc} {q : Addr} {a u : Chunk}

theorem partSafe (m : Mode) (z : Vector m) (typed : is_uint8_chunk a)
    (clean : is_uint8_chunk u) (live : valid_rw t q (suffixSize (params m)))
    (zero : Writer.cleared 0 (suffixSize (params m)) (line a q)) :
    let p := params m
    let ops := packPart m z q a
    let last := replay u a ops
    Safe t u a ops ∧ Frame a last q (suffixSize p) ∧
      Writer.cleared p.start (p.cap+p.rows) (line last q) ∧
      Writer.slice 0 p.start (line last q) = Writer.slice 0 p.start (HintLoop.startBuffer m z) := by
  obtain ⟨_,ok,eq,small,_⟩ := shape m
  let p := params m
  let xs := fun i => Candidate.field m (z i)
  have less : (params m).start ≤ suffixSize (params m) := Nat.le_add_right _ _
  have sub := (startRange live less).1
  have fit : (0+(layout m).count)*(layout m).bits ≤ 8*(params m).start := by
    rw [Nat.zero_add,eq]
    exact Nat.le_refl _
  obtain ⟨safe,puts⟩ := packingSafe xs typed clean ok fit small sub
  obtain ⟨steps,fr⟩ := Puts.project ok fit puts
  have run := Writer.stepsEq ok (Nat.lt_of_le_of_lt fit small) steps
  refine ⟨safe,prefixFrame fr less,?_,?_⟩
  · intro j
    have inside : p.start + j.val < suffixSize p := Nat.add_lt_add_left j.isLt _
    have old := zero ⟨p.start+j.val,inside⟩
    simp only [Nat.zero_add] at old
    have unchanged := frameIff.mp fr (shift q ((p.start+j.val : Nat) : Int))
      (by simp only [separated,shift]; unfold p; omega)
    exact (congrArg (fun k : Int => Fin.ofNat 256 k.toNat) unchanged).trans old
  · have z0 : Writer.cleared 0 p.start (line a q) := fun j =>
      zero ⟨j.val,Nat.lt_of_lt_of_le j.isLt less⟩
    have bound := Nat.lt_of_le_of_lt (Nat.le_of_eq eq) small
    rw [packPart,run,HintLoop.startBuffer,Writer.encode ok bound _ _ _ _ z0,
      Writer.encode ok bound _ _ _ _ (fun _ => rfl)]

theorem suffixLive (m : Mode) {w : Addr} (live : valid_rw t w (workCells m)) :
    valid_rw t (shift (atField m w .work_sig) (layout m).seed) (suffixSize (params m)) := by
  have extent := (extents m .work_sig).2.2.2.2.1
  change _ ≤ workCells m at extent
  exact (subrange (subrange live _ _ extent).2.1 _ _ (Nat.le_of_eq (shape m).2.2.2.2)).2.1

#print axioms shape
#print axioms partSafe
#print axioms suffixLive
end LatticePost.Reference.CSource.Refine
