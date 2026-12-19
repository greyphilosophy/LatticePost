import PutField
import Machine44

/-! Join the two field loops and the payload codec to the successful
    ML-DSA-44 operation. The public decoder equality also covers failures. -/
namespace LatticePost.Reference.Bits
open PointMass (Tuple)
open Stream (Byte)
open Seeded (Bytes)
open Wire (ProfileId)

def pack {bits n : Nat} (b : Nat) (xs : Tuple n (2^bits)) : Bytes b :=
  fun j => Fin.ofNat 256 (write xs 0 (fun _ => 0) j.val)

theorem packEq {bits n : Nat} (allowed : supported bits) (b : Nat)
    (xs : Tuple n (2^bits)) : pack b xs = Wire.octets b xs := by
  funext j
  apply Fin.ext
  simp only [pack,Fin.ofNat,writePack allowed,Nat.mod_eq_of_lt (Wire.octets b xs j).isLt]

def response44 (xs : Bytes 2304) : Codec44.Response :=
  fun i => 131072 - (field (read xs) (i.val*18) 18 : Int)
def response65 (xs : Bytes 3200) : Wire.Response :=
  fun i => 524288 - (field (read xs) (i.val*20) 20 : Int)

theorem response44Eq (xs : Bytes 2304) : response44 xs = Codec44.unpack xs := by
  funext i
  exact congrArg (fun z : Nat => 131072 - (z : Int))
    (readField (bits := 18) (by unfold supported; decide) (by decide) xs i)

theorem response65Eq (xs : Bytes 3200) : response65 xs = Wire.unpackZ xs := by
  funext i
  exact congrArg (fun z : Nat => 524288 - (z : Int))
    (readField (bits := 20) (by unfold supported; decide) (by decide) xs i)

theorem decode65Eq (i : ProfileId) (xs : Bytes 3200) :
    (Radix.run (Wire.capacity i) i (Wide.width i) (response65 xs)).map
      (fun x => (⟨i,x⟩ : Wire.Payload)) = Wire.recoverZ i (Wire.unpackZ xs) := by
  rw [response65Eq,Radix.run65]

theorem decode44Eq (i : ProfileId) (xs : Bytes 2304) :
    Radix.run (Codec44.capacity i) i (Codec44.width i) (response44 xs) =
    Codec44.recover i xs := by
  rw [response44Eq,Radix.run44,Codec44.recoverEq]

#print axioms packEq
#print axioms decode65Eq
#print axioms decode44Eq
end LatticePost.Reference.Bits

namespace LatticePost.Sign44.Packed
open Stream (Byte)
open Wire (Source)
open Seeded (Bytes)
open Reference
noncomputable section

def maskBase (i : Profile) (msg : Bytes (Codec44.capacity i)) : Vector :=
  let digits := (Radix.encode (Wire.radixPos i) msg 1024).2
  fun j =>
    let u := ((digits j).val : Int) - Wide.halfRadix i
    u * Codec44.width i + if u ≥ 0 then 1 else 0

theorem maskBaseEq (i : Profile) (msg : Bytes (Codec44.capacity i)) :
    maskBase i msg = lower i msg := by
  rw [maskBase,(Radix.encode44 i msg).2]
  rfl

def serialize (s : Signature) : List Byte :=
  List.ofFn s.1 ++ (List.ofFn (Bits.pack (bits := 18) 2304 (Codec44.fields s.2.1)) ++
    Wire.Sparse.packHint (rows := 4) 80 s.2.2)

theorem serializeEq (s : Signature) : serialize s = packSig s := by
  rw [serialize,Bits.packEq (by unfold Bits.supported; decide)]
  rfl

def oracle (src : Source) (x : Input) : Seeds :=
  let highBytes := Bits.pack (bits := 6) 768 (padded x.2)
  Stream.first 32 (src (false,List.ofFn x.1 ++ List.ofFn highBytes))

theorem oracleEq (src : Source) : oracle src = challengeHash src := by
  funext x
  rw [oracle,Bits.packEq (by unfold Bits.supported; decide)]
  rfl

def recover (p : Recall44.Packet) : Option Recall44.Ordinary := do
  guard (p.2.length = 2420)
  let i ← Wire.profile p.1
  let body ← Radix.run (Codec44.capacity i) i (Codec44.width i)
    (Bits.response44 (Wire.front 2304 (p.2.drop 32)))
  return Recall44.checkPair p (List.ofFn body)

theorem recoverEq (p : Recall44.Packet) : recover p = Recall44.convert p := by
  simp only [recover,Bits.decode44Eq,Recall44.convert,Recall44.decode,Option.bind_eq_bind,
    Option.pure_def,Option.map_bind,Function.comp_def,Option.map_some]

def trial (a : Matrix) (sk : Secrets) (src : Source) (pk : List Byte)
    (i : Profile) (msg : Bytes (Codec44.capacity i)) (words : RandomMask) : Result :=
  (Machine.offsets i words).bind fun x =>
    let lo := maskBase i msg
    let y := maskAt lo x
    let v := oracle src (digestBytes src pk (framed i msg),
      encode (flatten (Machine.matrixProduct a y)))
    (Machine.challenge src v).map fun c =>
      Machine.finish a sk (relation a sk) (width i) lo y v c

theorem trialEq (a : Matrix) (sk : Secrets) (src : Source) (pk : List Byte)
    (i : Profile) (msg : Bytes (Codec44.capacity i)) (words : RandomMask) :
    trial a sk src pk i msg words = Machine.trial a sk src pk i msg words := by
  simp only [trial,maskBaseEq,oracleEq,Machine.trial,Machine.seedAt]

theorem honest (a : Matrix) (sk : Secrets) (rho : Rho) (src : Source) (f : Expand)
    (agrees : ∀ v c, ball src v = some c → f v = c)
    (i : Profile) (msg : Bytes (Codec44.capacity i)) (x : RandomMask) (s : Signature)
    (ok : trial a sk src (pkBytes rho (compress (relation a sk))) i msg x = some (some s)) :
    (serialize s).length = 2420 ∧
    recover (Wire.code i,serialize s) = some (framed i msg,serialize s) ∧
    ordinary a (pkBytes rho (compress (relation a sk))) src f (framed i msg,serialize s) := by
  rw [trialEq] at ok
  rw [recoverEq,serializeEq]
  exact Machine.honest a sk rho src f agrees i msg x s ok

#print axioms maskBaseEq
#print axioms serializeEq
#print axioms oracleEq
#print axioms recoverEq
#print axioms trialEq
#print axioms honest
end
end LatticePost.Sign44.Packed
