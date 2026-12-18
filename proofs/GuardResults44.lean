import GuardNumbers
import Guard44

/-! All 33 tags and three caps. No randomness assumption on the
    expanded key or the expansion source enters these upper bounds. -/
namespace LatticePost.Completion.Mode44
open Guard
open PointMass (tuples)
open Sign44 (tables Digest)
set_option exponentiation.threshold 90000
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

def line (i : Wire.ProfileId) := rows44.getD i.val default

theorem identifies : rows44.length = 33 ∧ ∀ i : Wire.ProfileId,
    (line i).tag = (Wire.code i).val ∧ (line i).size = Codec44.capacity i := by
  decide +kernel

theorem checked : ∀ i : Wire.ProfileId, ∀ j : Fin 3,
    valid ((Codec44.width i+156)^1024) ((Codec44.width i)^1024) (line i) j = true := by
  decide +kernel

theorem reported (m : Job) (mu : Key → Digest) (k : Key) (src : Wire.Source)
    (j : Fin 3) :
    certified (byteCount m mu k src (2^slot j))
      (tables.xs.length * (tuples 4276 256).xs.length^(2^slot j))
      (Guard.select (line m.idx) j) := by
  have pos : 0 < D m := Nat.pow_pos (show 0 < W m + 156 by omega)
  exact readBound (line m.idx) j pos (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
    (upper m mu k src _) (checked m.idx j)

#print axioms identifies
#print axioms checked
#print axioms reported
end LatticePost.Completion.Mode44
