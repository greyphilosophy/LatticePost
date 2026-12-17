import WireResponse

/-! Payload recovery for the 18-bit response layout. No signing probability,
    hash, verification or computational security claim is made here. -/
namespace LatticePost.Codec44
open Stream Wire Seeded PointMass
set_option exponentiation.threshold 42000

def capacity (i : ProfileId) : Nat :=
  [128,256,330,384,425,458,487,512,533,553,570,586,601,615,628,640,651,661,
   671,681,690,698,707,714,722,729,736,743,749,756,762,768,1152].getD i.val 0

def width (i : ProfileId) := 130993 / Wide.halfRadix i

theorem capacities : ∀ i, 256^(capacity i) ≤ (radix i)^1024 ∧
    (radix i)^1024 < 256^(capacity i+1) := by decide +kernel

theorem intervals : ∀ i, 0 < width i ∧ width i * Wide.halfRadix i ≤ 130993 :=
  by decide +kernel

def label : List Byte :=
  ("Test only / ML-DSA-44 recovery / v1.0".toList.map fun c => Fin.ofNat 256 c.toNat) ++ [0]

theorem lengths : label.length = 38 ∧ ∀ i, 66 < 105 + capacity i ∧
    105 + capacity i ≠ 832 ∧ 105 + capacity i < 1312 := by decide +kernel

abbrev Response := Fin 1024 → Int
def fields (z : Response) : Tuple 1024 262144 :=
  fun j => Fin.ofNat 262144 (131072 - z j).toNat

def pack (z : Response) := octets 2304 (fields z)
def unpack (data : Bytes 2304) : Response :=
  let v := emit 262144 (by decide) 1024 (value data)
  fun j => 131072 - (v j).val

theorem roundTrip (z : Response) (bound : ∀ j, -130993 ≤ z j ∧ z j ≤ 130993) :
    unpack (pack z) = z := by
  have eq := packRound (fields z) (by decide) (w := 2304) (by decide +kernel)
  unfold unpack pack
  rw [eq]
  funext j
  have := bound j
  simp only [fields,Fin.ofNat]
  omega

variable (i : ProfileId)

def digits (msg : Bytes (capacity i)) := emit (radix i) (radixPos i) 1024 (value msg)

def inside (msg : Bytes (capacity i)) (z : Response) : Prop :=
  ∀ j, let u := ((digits i msg j).val : Int) - Wide.halfRadix i
       let low := u * width i + if u ≥ 0 then 1 else 0
       low ≤ z j ∧ z j < low + width i

def readDigits (z : Response) : Tuple 1024 (radix i) :=
  fun j => ⟨(indexOf (Wide.halfRadix i) (width i) (z j)).toNat % radix i,
    Nat.mod_lt _ (radixPos i)⟩

def decodeResponse (z : Response) : Option (Bytes (capacity i)) :=
  let v := value (readDigits i z)
  if (∀ j, z j ≠ 0 ∧ (z j).natAbs ≤ width i * Wide.halfRadix i) ∧ v < 256^capacity i
  then some (emit 256 (by decide) (capacity i) v) else none

/-- Compute the response integer once, before checking all 1,024 positions. -/
def recover (data : Bytes 2304) : Option (Bytes (capacity i)) :=
  let bits := value data
  let v := emit 262144 (by decide) 1024 bits
  decodeResponse i (fun j => 131072 - (v j).val)

theorem recoverEq (data : Bytes 2304) : recover i data = decodeResponse i (unpack data) := rfl

private theorem digitBound (d h w x : Int) (hw : 0 < w) (lo : 0 ≤ d) (hi : d < 2*h)
    (ok : let a := (d-h)*w + if d-h ≥ 0 then 1 else 0
          a ≤ x ∧ x < a+w) : -(w*h) ≤ x ∧ x ≤ w*h := by
  have l := Int.mul_le_mul_of_nonneg_left (show -h ≤ d-h by omega) (Int.le_of_lt hw)
  have u := Int.mul_le_mul_of_nonneg_left (show d-h ≤ h-1 by omega) (Int.le_of_lt hw)
  rw [Int.mul_neg, Int.mul_comm w (d-h)] at l
  rw [Int.mul_sub w h 1,Int.mul_one,Int.mul_comm w (d-h)] at u
  dsimp only at ok
  split at ok <;> omega

theorem recovery (msg : Bytes (capacity i)) (z : Response) (ok : inside i msg z)
    : recover i (pack z) = some msg := by
  have range (j : Fin 1024) : (z j).natAbs ≤ width i * Wide.halfRadix i := by
    have lt := (digits i msg j).isLt
    unfold radix at lt
    have h := digitBound (digits i msg j).val (Wide.halfRadix i) (width i) (z j)
      (Int.natCast_pos.mpr (intervals i).1) (by omega) (by omega) (ok j)
    rw [← Int.natCast_mul] at h
    omega
  have bound : ∀ j, -130993 ≤ z j ∧ z j ≤ 130993 := by
    intro j
    have := Nat.le_trans (range j) (intervals i).2
    omega
  have loc := fun j => locate (digits i msg j).val (Wide.halfRadix i) (width i) (z j)
    (Int.natCast_pos.mpr (intervals i).1) (ok j)
  have eq : readDigits i z = digits i msg := by
    funext j
    apply Fin.ext
    simp only [readDigits,(loc j).2,Int.toNat_natCast,Nat.mod_eq_of_lt (digits i msg j).isLt]
  have fits := Nat.lt_of_lt_of_le (valueBound msg) (capacities i).1
  have nz := fun j => And.intro (loc j).1 (range j)
  simp only [recoverEq,decodeResponse,roundTrip z bound,eq,digits,readEmit _ _ fits,emitRead]
  exact if_pos ⟨nz,valueBound msg⟩

#print axioms capacities
#print axioms intervals
#print axioms lengths
#print axioms roundTrip
#print axioms recovery
end LatticePost.Codec44
