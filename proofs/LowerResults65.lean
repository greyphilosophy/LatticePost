import LowerNumbers
import RetainedTables

/-! Kernel-checked lower endpoints for all profile tags. The key and
    commitment table are held fixed across retries and averaged here. -/
namespace LatticePost.Completion.Mode65
open Guard (slot)
open PointMass (product Space)
open ClassicalGame (tables Digest Expand)
noncomputable section
set_option exponentiation.threshold 90000
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

def lowerLine (i : Wire.ProfileId) := Lower.rows65.getD i.val default

theorem lowerTags : Lower.rows65.length = 33 ∧ ∀ i : Wire.ProfileId,
    (lowerLine i).tag = (Wire.code i).val ∧ (lowerLine i).size = Wire.capacity i := by
  decide +kernel

theorem lowerChecked : ∀ i : Wire.ProfileId, ∀ j : Fin 3,
    Lower.valid ((Wide.width i+392)^1280) ((Wide.width i)^1280)
      256 (2^2301) (2^41) (2^309) (lowerLine i) j = true := by
  decide +kernel

theorem idealFloor (m : Job) (mu : Key → Digest) (f : Expand)
    (nd : ∀ v, ((f v).val.map Prod.fst).Nodup) (j : Fin 3) :
    Lower.certified (completed m mu f (2^slot j)) (population (2^slot j))
      (Lower.select (lowerLine m.idx) j).ideal := by
  have pos : 0 < D m := Nat.pow_pos (show 0 < W m + 392 by omega)
  exact Lower.ideal (lowerLine m.idx) j pos (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
    (Nat.pow_pos (by decide)) (geometricTable m mu f nd _) (lowerChecked m.idx j)

variable {n : Nat} (es : Space IndexTable n) (aux : Stream.Aux)

def finitePopulation (t : Nat) :=
  (es.xs.length * Stream.maskTapes.xs.length^t) *
    ((product keySet matrices).xs.length * tables.xs.length)

theorem finiteFloor (m : Job) (mu : Key → Digest) (j : Fin 3) :
    Lower.certified (finiteWins es aux m mu (2^slot j)) (finitePopulation es (2^slot j))
      (Lower.select (lowerLine m.idx) j).finite := by
  have pos : 0 < D m := Nat.pow_pos (show 0 < W m + 392 by omega)
  have keep := Lower.retention (tableFraction es aux) (usable m.idx) (retained m.idx) (2^slot j)
  have h := Lower.finite (lowerLine m.idx) j pos (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
    (Nat.pow_pos (by decide)) keep (finiteGeometric es aux m mu _) (lowerChecked m.idx j)
  have eq (t : Nat) : population t =
      ((product keySet matrices).xs.length * tables.xs.length)*coins^t := by
    rw [tables.size,Nat.mul_assoc]
    rfl
  exact Lower.unscale _ (populationPositive _) (eq _) h

#print axioms lowerTags
#print axioms lowerChecked
#print axioms idealFloor
#print axioms finiteFloor
end
end LatticePost.Completion.Mode65
