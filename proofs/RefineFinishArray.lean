import RefineHintArray

/-! A finite executable comparison of the entire suffix history. -/
namespace LatticePost.Reference.CSource.Refine
open Typed
open HintLoop (params Residual)
open Candidate (Vector)
open Recovery (Mode layout)
set_option maxHeartbeats 2100000

def finiteSuffix (m : Mode) (q : Addr) (z : Vector m)
    (h : Wire.Sparse.Bits (params m).rows) (other : Bool) :=
  let p := params m
  let bits := (layout m).bits
  let blank : Writer.Buffer := Array.replicate (suffixSize p) 0
  let xs := fun i => Candidate.field m (z i)
  let ready := Writer.writeArray 0 bits xs 0 blank
  zeroStores q (suffixSize p) ++ (arrayLog q bits (List.ofFn xs) 0 blank ++
    arrayTail p q h ready other)

theorem finiteSuffixEq (m : Mode) (q : Addr) (z : Vector m)
    (h : Wire.Sparse.Bits (params m).rows) (other : Bool) {t : Alloc} {a u : Chunk}
    (typed : is_uint8_chunk a) (clean : is_uint8_chunk u)
    (live : valid_rw t q (suffixSize (params m))) :
    finiteSuffix m q z h other = suffixOps m q a u z h other := by
  let p := params m
  let blank : Writer.Buffer := Array.replicate (suffixSize p) 0
  let xs := fun i => Candidate.field m (z i)
  let init := zeroStores q (suffixSize p)
  let start := replay u a init
  let first := packPart m z q start
  let ready := replay u start first
  obtain ⟨valid,ok,eq,small,_⟩ := shape m
  have startTyped : is_uint8_chunk start := replayTyped clean typed _
  have cleared := (storesClear live u a).2
  have len : blank.size = suffixSize (params m) := Array.size_replicate ..
  have sub : (params m).start ≤ suffixSize (params m) := Nat.le_add_right ..
  have rep : Writer.represents blank (line start q) := by
    intro j lt
    rw [Array.getElem?_eq_getElem lt]
    rw [len] at lt
    have zero : start (shift q j) = 0 := cleared.zero j (by omega) (Int.ofNat_lt.mpr lt)
    simp only [blank,Array.getElem_replicate,line,byte,zero]
    rfl
  have fit : (0+(layout m).count)*(layout m).bits ≤ 8*(params m).start := by
    rw [Nat.zero_add,eq]
    exact Nat.le_refl _
  have complete : 8*blank.size < 2^32 := by rw [len]; cases m <;> decide
  have fitAll := Nat.le_trans fit (Nat.mul_le_mul_left 8 (show (params m).start ≤ blank.size
    by rw [len]; exact sub))
  have logged := arrayLogEq q xs blank _ rep ok fitAll complete
  have put := (packingSafe xs startTyped clean ok fit small (startRange live sub).1).2
  have steps := (Puts.project ok fit put).1
  have mem : line ready q = (Writer.execute 0 (layout m).bits xs 0 (line start q)).1 :=
    Writer.stepsEq ok (Nat.lt_of_le_of_lt fit small) steps
  have readyRep := Writer.writeArrayEq 0 (layout m).bits 0 xs blank _ rep
  have same : Writer.represents (Writer.writeArray 0 (layout m).bits xs 0 blank) (line ready q) := by
    rw [mem]
    exact readyRep.2
  have back := arrayTailEq valid h other (readyRep.1.trans len) same
  change init ++ (arrayLog q (layout m).bits (List.ofFn xs) 0 blank ++
    arrayTail (params m) q h (Writer.writeArray 0 (layout m).bits xs 0 blank) other) =
    init ++ (first ++ tailBytes (params m) q h ready other)
  rw [logged,back]
  rfl

#print axioms finiteSuffixEq
end LatticePost.Reference.CSource.Refine
