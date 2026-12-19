import RefineScan

/-! Connect the per-field and carry proofs in one shared chunk. Even
    disjoint subranges of the same allocation are permitted here. -/
namespace LatticePost.Reference.CSource.Refine
open Typed Recovery
open Wire (ProfileId)
set_option maxHeartbeats 1800000

def readsAt (m : Mode) (s : Addr) (xs : Buffer) : Fin (layout m).count → Log :=
  let l := layout m
  let data := Wire.front (count m) (xs.drop l.seed)
  fun j => loads (shift s l.seed) data (indices j.val l.bits)

def decoder (m : Mode) (i : ProfileId) (s p : Addr) (xs : Buffer) : Plan (capacity m i) :=
  walk (capacity m i) (radix (Wire.code i).val)
    (CValue.u32 (Recovery.width m (Wire.code i).val)) p (Recovery.response m xs) (readsAt m s xs)

def decodeOps (m : Mode) (i : ProfileId) (s p : Addr) (xs : Buffer) : Log :=
  .fill p (capacity m i) :: (decoder m i s p xs).log

theorem decoderResult (m : Mode) (i : ProfileId) (s p : Addr) (xs : Buffer) :
    (decoder m i s p xs).result = Recovery.decode m i xs := walkResult ..

variable {m : Mode} {t : Alloc} {a u : Chunk} {s p : Addr} {b : Nat}

theorem fieldAt (u : Chunk) (typed : is_uint8_chunk a)
    (src : valid_rd t s (layout m).signatureBytes) (j : Fin (layout m).count) :
    let xs := read a s (layout m).signatureBytes
    let ops := readsAt m s xs j
    Safe t u a ops ∧ replay u a ops = a ∧
    (layout m).gamma - (fieldRead (fun r => (a (shift (shift s (layout m).seed) r)).toNat)
      j.val (layout m).bits : Int) = Recovery.response m xs j := by
  obtain ⟨supported,eq,bound,fit⟩ := area m
  obtain ⟨safe,same,val⟩ := fieldLoads u typed (subRead src _ _ fit) supported (Nat.le_of_eq eq) bound j
  unfold count at fit
  simp only [readsAt,Recovery.response,count,frontView a s _ _ _ fit]
  exact ⟨safe,same,congrArg (fun v : Nat => ((layout m).gamma : Int) - v) val⟩

theorem cleared (live : valid_rw t p b) (a : Chunk) :
    view (write a p (zeros b)) p b = fun _ => 0 := by
  funext j
  simp only [view,line,byte,(clearBytes live a).zero j.val (by omega) (by omega)]
  rfl

theorem decodeSafe (i : ProfileId) (typed : is_uint8_chunk a) (clean : is_uint8_chunk u)
    (live : valid_rw t p (capacity m i)) (src : valid_rd t s (layout m).signatureBytes)
    (sep : separated s (layout m).signatureBytes p (capacity m i)) :
    let xs := read a s (layout m).signatureBytes
    let ops := decodeOps m i s p xs
    let last := replay u a ops
    Safe t u a ops ∧ Frame a last p (capacity m i) ∧
      Matches last p (Recovery.decode m i xs) := by
  let len := capacity m i
  let zero := write a p (zeros len)
  let xs := read a s (layout m).signatureBytes
  have start := (clearBytes live a).frame
  have fields : ∀ j, Stable t u zero p len (readsAt m s xs j) := by
    intro j cur good fr
    have same : read cur s (layout m).signatureBytes = xs := (transFrame start fr).preserve sep
    rw [← same]
    obtain ⟨ok,eq,_⟩ := fieldAt u good src j
    exact ⟨ok,eq⟩
  have sound : Sound t u zero p (decoder m i s p xs) :=
    walkSound _ _ _ _ (writeTyped typed _ _) clean live (cleared live a) fields
  obtain ⟨ok,frame,eq⟩ := sound
  rw [decoderResult] at eq
  exact ⟨⟨live,ok⟩,transFrame start frame,eq⟩

#print axioms decoderResult
#print axioms fieldAt
#print axioms decodeSafe
end LatticePost.Reference.CSource.Refine
