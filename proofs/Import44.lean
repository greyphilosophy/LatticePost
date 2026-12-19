import KeyValidation
import ByteJobs
import Comparison44

/-! A successful release under an accepted expanded mode 44 key
    verifies with the actual supplied public byte string. -/
namespace LatticePost.Reference.Key.Import44
open Sign44 Signer
open Stream (Byte)
open Seeded (Bytes)
noncomputable section

def rel (a : Matrix) : Relation mode44 := fun x j =>
  Transform.residue (flatten (relation a (Security.fromTape x)) j)

theorem matchesPK (rho : Rho) (a : Matrix) (x : Small mode44) :
    publicBytes rho (rel a x) =
    pkBytes rho (compress (relation a (Security.fromTape x))) := by
  let t := relation a (Security.fromTape x)
  have eq : (fun i => top (rel a x i)) = compress t := by
    funext i
    have h : 0 ≤ flatten t i ∧ flatten t i < 8380417 := honestRange _ _ _ _
    change top (Transform.residue (flatten t i)) =
      Fin.ofNat 1024 ((flatten t i + 4095)/8192).toNat
    simp only [top,Transform.residue,Fin.ext_iff,Fin.ofNat]
    omega
  rw [publicBytes,eq]
  rfl

def secret (sk pub : List Byte) := Security.fromTape (witness mode44 sk pub)

theorem installedPK (a : Matrix) (src : Wire.Source) (sk pub : List Byte)
    (ok : accepted src (rel a) sk pub) :
    pub = pkBytes (Wire.front 32 pub) (compress (relation a (secret sk pub))) :=
  (installed _ _ _ _ ok).1.trans (matchesPK _ _ _)

theorem release (a : Matrix) (src : Wire.Source) (sk pub : List Byte)
    (ok : accepted src (rel a) sk pub) (f : Expand) (i : Wire.ProfileId)
    (msg : Bytes (Codec44.capacity i)) (agrees : ∀ v c, ball src v = some c → f v = c)
    (random : Nat → Bytes 4276) (valid ready : Bool) (cap : Nat)
    (st : State) (qs : List (Job (List Byte))) (r : Signer.Result (List Byte)) (xs : List Byte)
    (mem : (byteJob (Checked.draw a (secret sk pub) (Wire.front 32 pub) src i msg)
      Packed.serialize random valid ready cap,r) ∈ reports st qs)
    (sent : r.status = .sent xs) :
    xs.length = 2420 ∧ Packed.recover (Wire.code i,xs) = some (framed i msg,xs) ∧
      ordinary a pub src f (framed i msg,xs) := by
  have h := Checked.report _ _ _ _ f _ _ agrees _ _ _ _ _ _ _ _ mem sent
  rw [← installedPK _ _ _ _ ok] at h
  exact h

#print axioms installedPK
#print axioms release
end
end LatticePost.Reference.Key.Import44
