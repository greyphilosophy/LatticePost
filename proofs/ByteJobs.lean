import InputWords
import Call44
import Call65

/-! A report is tied to a particular input buffer at a charged position.
    Keep all three outcomes when projecting signatures to bytes. -/
namespace LatticePost.Reference.Signer
open Seeded (Bytes)
open PointMass (Tuple)
open Stream (Byte)
variable {n : Nat} {α : Type}

def byteJob (draw : Tuple n (2^32) → Event α) (pack : α → List Byte)
    (random : Nat → Bytes (4*n)) (valid ready : Bool) (cap : Nat) : Job (List Byte) :=
  ⟨valid,ready,cap,fun j => (draw (InputWords.read (random j))).map (Option.map pack)⟩

theorem provenance (draw : Tuple n (2^32) → Event α) (pack : α → List Byte)
    (random : Nat → Bytes (4*n)) (valid ready : Bool) (cap : Nat)
    (st : State) (qs : List (Job (List Byte))) (r : Signer.Result (List Byte)) (xs : List Byte)
    (mem : (byteJob draw pack random valid ready cap,r) ∈ reports st qs)
    (sent : r.status = .sent xs) :
    ∃ j ∈ positions st qs, ∃ s, pack s = xs ∧
      draw (InputWords.read (random j)) = some (some s) := by
  obtain ⟨j,inRange,h⟩ := everyRelease _ _ _ _ _ mem sent
  refine ⟨j,inRange,?_⟩
  simp only [byteJob,Option.map_eq_some_iff] at h
  obtain ⟨_,hit,s,rfl,rfl⟩ := h
  exact ⟨s,rfl,hit⟩

#print axioms provenance
end LatticePost.Reference.Signer

namespace LatticePost.Sign44.Checked
open Reference Signer
open Seeded (Bytes)
open Stream (Byte)

theorem report (a : Matrix) (sk : Secrets) (rho : Rho) (src : Wire.Source) (f : Expand)
    (i : Profile) (msg : Bytes (Codec44.capacity i))
    (agrees : ∀ v c, ball src v = some c → f v = c)
    (random : Nat → Bytes 4276) (valid ready : Bool) (cap : Nat)
    (st : State) (qs : List (Job (List Byte))) (r : Signer.Result (List Byte)) (xs : List Byte)
    (mem : (byteJob (draw a sk rho src i msg) Packed.serialize random valid ready cap,r)
      ∈ reports st qs)
    (sent : r.status = .sent xs) :
    xs.length = 2420 ∧
    Packed.recover (Wire.code i,xs) = some (framed i msg,xs) ∧
    ordinary a (pkBytes rho (compress (relation a sk))) src f (framed i msg,xs) := by
  obtain ⟨j,_,s,rfl,hit⟩ := provenance _ _ _ _ _ _ _ _ _ _ mem sent
  exact honest a sk rho src f i msg agrees (InputWords.read (random j)) s hit

#print axioms report
end LatticePost.Sign44.Checked

namespace LatticePost.Reference.Mode65
open PointMass Transform ClassicalGame Classical Bounds QuantumForgery Wide.ForgeryGame Signer
open Seeded (Bytes)
open Stream (Byte)

theorem report (a : Matrix) (x : Witness) (rho : Seeded.Seed) (src : Wire.Source)
    (p : Wire.Payload) (random : Nat → Bytes 5300) (valid ready : Bool) (cap : Nat)
    (st : State) (qs : List (Job (List Byte))) (r : Signer.Result (List Byte)) (xs : List Byte)
    (mem : (byteJob (draw a x rho src p) serialize random valid ready cap,r) ∈ reports st qs)
    (sent : r.status = .sent xs) :
    xs.length = 3309 ∧
    (∃ s, recover (Wire.code p.idx) xs = some (p,s)) ∧
    ∃ test : Check,
      RoundedBridge.byteJudge src rho a (publicKey x a)
        (some (Wire.framed p,xs)) = some test ∧
      test.accept (Wire.rawH src test.input) = true := by
  obtain ⟨j,_,s,rfl,hit⟩ := provenance _ _ _ _ _ _ _ _ _ _ mem sent
  have h := honest a x rho src p (InputWords.read (random j)) s hit
  exact ⟨h.1,⟨s,h.2.1⟩,h.2.2⟩

#print axioms report
end LatticePost.Reference.Mode65
