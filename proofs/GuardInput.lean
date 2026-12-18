import GuardTable
import UniformBytes

/-! Count the same trial alphabet in bytes, with failed finite reads
    or aborts allowed to remove, but never add, releases. -/
namespace LatticePost.Completion.Guard
open PointMass Reference
open Signer (award released Event)
variable {n : Nat} {A O : Type}

def paid : Event O → Nat := award released

theorem paidSome (s : Option O) : paid (some s) = bit (s.isSome = true) := by
  cases s <;> simp [paid,award,released,bit]

theorem boundInput (ds : List A) (cond : Tuple n (2^32) → Prop) [DecidablePred cond]
    (look : A → Option O) (f g : Tuple n (2^32) → Event O)
    (dominates : ∀ x, paid (f x) ≤ paid (g x))
    (law : total (tuples n (2^32)).xs (fun x => paid (g x)) * ds.length =
      total (tuples n (2^32)).xs (fun x => total ds (fun d =>
        paid (if cond x then some (look d) else none)))) :
    let ys := (tuples (4*n) 256).xs
    total ys (success (fun y => f (InputWords.read y))) * ds.length ≤
      ys.length * total ds (fun d => bit ((look d).isSome = true)) := by
  let words := (tuples n (2^32)).xs
  have size : (tuples (4*n) 256).xs.length = words.length := by
    rw [Space.size, Nat.pow_mul]
    exact (tuples n (2^32)).size.symm
  dsimp only
  rw [size,show success (fun y => f (InputWords.read y)) =
      (fun y => paid (f (InputWords.read y))) by rfl,
    Setup.wordBytes (n := n) (fun x => paid (f x))]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (monotone words dominates)) ?_
  rw [law,← constant]
  apply monotone
  intro x
  apply monotone
  intro d
  split
  · exact Nat.le_of_eq (paidSome _)
  · exact Nat.zero_le _

#print axioms boundInput
end LatticePost.Completion.Guard
