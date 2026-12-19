import SupportVolume
import SurvivalRate

/-! Transfer an upper bound for an offset draw to the actual finite
    private buffer. Unfilled buffers contribute zero releases. -/
namespace LatticePost.Reference.Support
open PointMass (Tuple Space tuples total monotone constant)
open Stream (swapDigits enough Byte)
open Signer Classical
variable {α : Type} {n k d bound : Nat}

def yes (e : Event α) := award released e

theorem binary (e : Event α) : yes e ≤ 1 := by
  cases e with
  | none => simp [yes,award,released]
  | some u => cases u <;> simp [yes,award,released]

theorem mapped (e : Event α) (pack : α → List Byte) :
    yes (e.map (Option.map pack)) = yes e := by
  cases e with
  | none => rfl
  | some u => cases u <;> rfl

theorem uniform (c : Seeded.Codec (2^32) d) (pad : Tuple k d)
    (draw : Tuple n (2^32) → Event α) (step : Tuple k d → Event α)
    (eq : ∀ x, draw x = if enough c k x then step (swapDigits c x pad).2 else none)
    (cap : total (tuples k d).xs (fun z => yes (step z)) ≤ bound) :
    total (tuples n (2^32)).xs (fun x => yes (draw x)) * d^k ≤ (2^32)^n * bound := by
  let inputs := tuples n (2^32)
  let outputs := tuples k d
  have e := Setup.exchange inputs outputs (fun p => swapDigits c p.1 p.2)
    (fun z => Stream.twiceDigits c z.1 z.2) (fun z => yes (step z.2))
  rw [PointMass.scale]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ cap)
  rw [show (2^32)^n * total (tuples k d).xs (fun z => yes (step z)) =
      total inputs.xs (fun _ => total outputs.xs (fun z => yes (step z))) by
      rw [constant,Space.size],← e]
  apply monotone
  intro x
  have h : yes (draw x) * d^k = total outputs.xs (fun _ => yes (draw x)) := by
    rw [constant,Space.size,Nat.mul_comm]
  rw [h]
  apply monotone
  intro y
  rw [eq]
  split
  · rename_i ok
    rw [Sign44.acceptedSwap c x pad y ok]
    exact Nat.le_refl _
  · exact Nat.zero_le _

theorem byteBound (c : Seeded.Codec (2^32) d) (pad : Tuple k d)
    (draw : Tuple n (2^32) → Event α) (step : Tuple k d → Event α) (pack : α → List Byte)
    (eq : ∀ x, draw x = if enough c k x then step (swapDigits c x pad).2 else none)
    (cap : total (tuples k d).xs (fun z => yes (step z)) ≤ bound) :
    let xs := (tuples (4*n) 256).xs
    total xs (fun x => yes (Sequence.rule draw pack x)) * d^k ≤ xs.length * bound := by
  simp only [Sequence.rule,mapped]
  rw [Setup.wordBytes (fun x => yes (draw x)),Space.size,Nat.pow_mul]
  exact uniform c pad draw step eq cap

#print axioms uniform
#print axioms byteBound
end LatticePost.Reference.Support
