import JobGeometric
import SharedYield65

/-! Same key and same table, preserving the exact geometric factor. -/
namespace LatticePost.Completion.Mode65
open PointMass (product total bit)
open ClassicalGame (Expand Digest seeds tables)
open Wide (bundles offsets honest marginal)
open Classical
noncomputable section
set_option exponentiation.threshold 90000
set_option maxHeartbeats 900000

variable (m : Job) (mu : Key → Digest) (f : Expand)
  (nd : ∀ v, ((f v).val.map Prod.fst).Nodup)

include nd
theorem geometricTable (t : Nat) :
    2^2301 * (256*wins (D m) (G m) (D m-G m) t*population t) ≤
      1000*D m^t*(2^2301*completed m mu f t + t*t*population t) := by
  have vp : 0 < seeds.xs.length := by rw [seeds.size]; exact Nat.pow_pos (by decide)
  have gp : 0 < G m := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) (range m).1)
  have avg := Wide.averagePeak
  rw [show ClassicalGame.setups = matrices by rfl] at avg
  exact Job.geometricTable (product keySet matrices).xs bundles.xs seeds tables
    (rule f) (message m mu) t (D m) (G m) (fun k => Wide.peak k.2)
    (2^2301) Wide.nonempty vp gp (fun k => Wide.atoms k.2)
    (Job.extendPeak keySet matrices Wide.peak (2^2301) bundles.xs.length avg)
    (eventRate m mu f nd)

#print axioms geometricTable
end
end LatticePost.Completion.Mode65
