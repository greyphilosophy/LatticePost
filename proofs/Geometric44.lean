import JobGeometric
import SharedYield44

/-! Same key and same table, preserving the exact geometric factor. -/
namespace LatticePost.Completion.Mode44
open PointMass (product total bit)
open Sign44 (Expand Digest seeds tables)
open Sign44 (bundles offsets honest marginal)
open Classical
noncomputable section
set_option exponentiation.threshold 90000
set_option maxHeartbeats 900000

variable (m : Job) (mu : Key → Digest) (f : Expand)
  (nd : ∀ v, ((f v).val.map Prod.fst).Nodup)

include nd
theorem geometricTable (t : Nat) :
    2^2280 * (286*wins (D m) (G m) (D m-G m) t*population t) ≤
      1000*D m^t*(2^2280*completed m mu f t + t*t*population t) := by
  have vp : 0 < seeds.xs.length := by rw [seeds.size]; exact Nat.pow_pos (by decide)
  have gp : 0 < G m := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) (range m).1)
  have avg := Sign44.averagePeak
  rw [show Sign44.setups = matrices by rfl] at avg
  exact Job.geometricTable (product keySet matrices).xs bundles.xs seeds tables
    (rule f) (message m mu) t (D m) (G m) (fun k => Sign44.peak k.2)
    (2^2280) Sign44.nonempty vp gp (fun k => Sign44.atoms k.2)
    (Job.extendPeak keySet matrices Sign44.peak (2^2280) bundles.xs.length avg)
    (eventRate m mu f nd)

#print axioms geometricTable
end
end LatticePost.Completion.Mode44
