import LowerEntries
import GuardInput

/-! Count release on the same padded tapes in octets or words. The
    recurrence preserves the distinction between retry and fatal exit. -/
namespace LatticePost.Completion
open PointMass Reference
open Signer (Event released score award retry)
variable {n : Nat} {O X K : Type}

theorem wordSize (n : Nat) :
    (tuples (4*n) 256).xs.length = (tuples n (2^32)).xs.length := by
  rw [Space.size, Nat.pow_mul]
  exact (tuples n (2^32)).size.symm

theorem byteScore (f : Tuple n (2^32) → Event O) (t : Nat) :
    score (tuples (4*n) 256).xs (fun _ => 0) released
      (fun b => f (InputWords.read b)) t =
    score (tuples n (2^32)).xs (fun _ => 0) released f t := by
  rw [Signer.scoreEq,Signer.scoreEq]
  rw [wordSize,Setup.wordBytes (fun x => award released (f x)),
    Setup.wordBytes (fun x => retry (f x))]

private theorem collect (xs : List X) (f : X → Nat) (a d y : Nat)
    (one : ∀ x, f x * a ≤ y * d) :
    total xs f * a ≤ (xs.length*y)*d := by
  rw [scale,Nat.mul_assoc,← constant]
  exact monotone xs one

theorem pool (xs : List X) (ks : List K) (f : X → K → Nat) (size : Nat)
    (e : Guard.Entry) (one : ∀ x k, Guard.certified (f x k) size e) :
    Guard.certified (total xs (fun x => total ks (f x))) (xs.length*(ks.length*size)) e := by
  constructor
  · exact collect xs _ _ _ _ (fun x => collect ks _ _ _ _ (fun k => (one x k).1))
  · have h := collect xs (fun x => total ks (f x)) (2^e.exponent) 1 (ks.length*size)
      (fun x => collect ks _ _ _ _ (fun k => by rw [Nat.mul_one]; exact (one x k).2))
    simpa only [Nat.mul_one] using h

#print axioms byteScore
#print axioms pool
end LatticePost.Completion
