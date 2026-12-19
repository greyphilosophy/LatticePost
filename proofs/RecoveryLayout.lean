import RecoveryDecisions
import ScalarProfiles
import SourceField
import Packed65

/-! Instantiate the matched decoder with the mode-specific C layouts,
    including the field reader, width division and capacity table. -/
namespace LatticePost.Reference.CSource.Recovery
open Stream (Byte)
open Seeded (Bytes)
open Wire (ProfileId)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

inductive Mode | small | large deriving DecidableEq

def layout : Mode → Layout
  | .small => layout44
  | .large => layout65

def capacity : Mode → ProfileId → Nat
  | .small => Codec44.capacity
  | .large => Wire.capacity

def span : Mode → ProfileId → Nat
  | .small => Codec44.width
  | .large => Wide.width

def size : Mode → Nat → Nat
  | .small => Mode44.lp_bytes
  | .large => CSource.Mode65.lp_bytes

def width : Mode → Nat → Int
  | .small => Mode44.width
  | .large => CSource.Mode65.width

theorem table (m : Mode) (t : Byte) :
    size m t.val = ((Wire.profile t).map (capacity m)).getD 0 := by
  cases m
  · exact (tagTable t).2.2.1
  · exact (tagTable t).2.2.2

theorem widths (m : Mode) (i : ProfileId) :
    0 < span m i ∧ span m i * Wide.halfRadix i < 4294967296 ∧
    CValue.u32 (width m (Wire.code i).val) = span m i ∧
    0 < capacity m i := by
  cases m <;> revert i <;> decide +kernel

theorem labelLengths (m : Mode) : (layout m).label.length + 1 = (layout m).head ∧
    (layout m).seed + (layout m).count * (layout m).bits / 8 ≤ (layout m).signatureBytes := by
  cases m <;> decide +kernel

def response (m : Mode) (xs : List Byte) : Fin (layout m).count → Int :=
  let l := layout m
  let data := Wire.front (l.count*l.bits/8) (xs.drop l.seed)
  fun j => (l.gamma : Int) - fieldRead (Bits.read data) j.val l.bits

theorem fields44 (xs : List Byte) :
    response .small xs = Codec44.unpack (Wire.front 2304 (xs.drop 32)) := by
  funext j
  have f := readFieldEq (bits := 18) (n := 1024) (by unfold Bits.supported; decide)
    (by decide) (by decide) (Wire.front 2304 (xs.drop 32)) j
  exact congrArg (fun x : Nat => 131072 - (x : Int)) f.2

theorem fields65 (xs : List Byte) :
    response .large xs = Wire.unpackZ (Wire.front 3200 (xs.drop 48)) := by
  funext j
  have f := readFieldEq (bits := 20) (n := 1280) (by unfold Bits.supported; decide)
    (by decide) (by decide) (Wire.front 3200 (xs.drop 48)) j
  exact congrArg (fun x : Nat => 524288 - (x : Int)) f.2

theorem signedRange (m : Mode) (xs : List Byte) (j : Fin (layout m).count) :
    (response m xs j).natAbs < 2147483648 := by
  cases m with
  | small =>
    rw [fields44]
    dsimp only [Codec44.unpack]
    have := (Wire.emit 262144 (by decide) 1024
      (Wire.value (Wire.front 2304 (xs.drop 32))) j).isLt
    omega
  | large =>
    rw [fields65]
    dsimp only [Wire.unpackZ]
    have := (Wire.emit 1048576 (by decide) 1280
      (Wire.value (Wire.front 3200 (xs.drop 48))) j).isLt
    omega

def decode (m : Mode) (i : ProfileId) (xs : List Byte) : Result (capacity m i) :=
  scan (capacity m i) (radix (Wire.code i).val)
    (CValue.u32 (width m (Wire.code i).val)) (response m xs)

theorem settings (m : Mode) (i : ProfileId) (xs : List Byte) :
    decode m i xs = scan (capacity m i) (Wire.radix i) (span m i) (response m xs) := by
  rw [decode,(widths m i).2.2.1,(tagTable (Wire.code i)).1,Wire.profileCode]
  rfl

theorem decoder (m : Mode) (i : ProfileId) (xs : List Byte) :
    (decode m i xs).1 = Radix.run (capacity m i) i (span m i) (response m xs) := by
  rw [settings]
  exact scanExact _ i (widths m i).1 (widths m i).2.1 _ (signedRange m xs)

theorem decode44 (i : ProfileId) (xs : List Byte) :
    (decode .small i xs).1 = Codec44.recover i (Wire.front 2304 (xs.drop 32)) := by
  rw [decoder,fields44,Codec44.recoverEq]
  exact Radix.run44 _ _

theorem decode65 (i : ProfileId) (xs : List Byte) :
    ((decode .large i xs).1.map (fun a => (⟨i,a⟩ : Wire.Payload))) =
    Wire.recoverZ i (Wire.unpackZ (Wire.front 3200 (xs.drop 48))) := by
  rw [decoder,fields65]
  exact Radix.run65 _ _

theorem decisionsOfSuccess (m : Mode) (i : ProfileId) (xs : List Byte)
    (a : Bytes (capacity m i)) (ok : (decode m i xs).1 = some a) :
    (decode m i xs).2 = publicTrace i (layout m).count a := by
  rw [settings] at ok ⊢
  exact scanPublic i (widths m i).1 (widths m i).2.1 _ (signedRange m xs) a ok

#print axioms table
#print axioms widths
#print axioms labelLengths
#print axioms signedRange
#print axioms decode44
#print axioms decode65
#print axioms decisionsOfSuccess
end LatticePost.Reference.CSource.Recovery
