import SharedJob
import HonestYield65

/-! Exact single-attempt and capped repeated-attempt inequalities for
    the expanded-key ideal-table signing job in ML-DSA-65. -/
namespace LatticePost.Completion.Mode65
open PointMass (product total bit)
open ClassicalGame (Expand Digest seeds tables)
open Wide (bundles offsets honest marginal)
open Classical
noncomputable section
set_option exponentiation.threshold 90000
set_option maxHeartbeats 900000

def rule (f : Expand) (k : Key) := honest k.2 (secret k.1) f
def message (m : Job) (mu : Key → Digest) (k : Key) : Wide.Msg :=
  ⟨m.idx,lo m,mu k⟩

def completed (m : Job) (mu : Key → Digest) (f : Expand) (t : Nat) :=
  Job.successes (product keySet matrices).xs bundles.xs seeds tables
    (rule f) (message m mu) t

def population (t : Nat) :=
  Job.population (product keySet matrices).xs bundles.xs seeds tables t

theorem populationPositive (t : Nat) : 0 < population t := by
  have kp : 0 < (product keySet matrices).xs.length := by
    rw [(product keySet matrices).size]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have vp : 0 < seeds.xs.length := by rw [seeds.size]; exact Nat.pow_pos (by decide)
  exact Nat.mul_pos kp (Nat.mul_pos ClassicalGame.tablePositive
    (Nat.pow_pos (Nat.mul_pos Wide.nonempty vp)))

variable (m : Job) (mu : Key → Digest) (f : Expand)
  (nd : ∀ v, ((f v).val.map Prod.fst).Nodup)

theorem checkSame (k : Key) (v : Seeds) (d : PointMass.Mask (Wide.source m.idx)) :
    ClassicalGame.check (w := W m) k.2 (secret k.1) f (lo m) d v =
    ClassicalGame.check (w := W m) k.2 (secret k.1) (fun _ => f v) (lo m) d v := by
  simp only [ClassicalGame.check]

include nd
theorem eventRate :
    Job.Rate 256 1000 (product keySet matrices).xs (bundles.xs.length*seeds.xs.length)
      (D m) (G m) (fun k => Job.events bundles.xs seeds.xs (rule f k) (message m mu k)) := by
  let draw := fun v => (⟨v,f v,nd v⟩ : Draw)
  refine Job.selectedRate (product keySet matrices).xs seeds.xs bundles.xs.length (D m) (G m)
    (fun v => successes m (draw v)) (fun k => Job.events bundles.xs seeds.xs (rule f k) (message m mu k))
    (fun v => gateCap m (draw v)) (fun v => singleAttempt m (draw v)) ?_
  intro k
  let atSeed := fun x v => bit (released m (draw v) k x)
  have e (d : Wide.Bundle) (v : Seeds) :
      bit (((rule f k).check (message m mu k) d v).isSome = true) = atSeed (d m.idx) v := by
    dsimp only [rule,honest,message,atSeed,released,draw]
    rw [checkSame m f k v]
    exact congrArg (@bit _) (Subsingleton.elim _ _)
  have h := marginal m.idx (fun x => total seeds.xs (atSeed x))
  rw [(offsets m.idx).size,PointMass.commute (offsets m.idx).xs seeds.xs atSeed] at h
  simp only [Job.events,e]
  rw [Nat.mul_comm (D m)]
  exact h

theorem singleTable :
    256*G m*population 1 ≤ 1000*D m*completed m mu f 1 :=
  Job.sharedFirst _ bundles.xs seeds tables (rule f) (message m mu) _ _ (eventRate m mu f nd)

/-- Divide by 1000*(D+tG)*2^2301*population. Only the signing job reads
    the independent uniform challenge table, shared across all attempts. -/
theorem sharedTable (t : Nat) :
    2^2301 * (256*(t*G m)*population t) ≤
      1000*(D m+t*G m)*(2^2301*completed m mu f t + t*t*population t) := by
  have vp : 0 < seeds.xs.length := by rw [seeds.size]; exact Nat.pow_pos (by decide)
  have avg := Wide.averagePeak
  rw [show ClassicalGame.setups = matrices by rfl] at avg
  exact Job.sharedBatch (product keySet matrices).xs bundles.xs seeds tables
    (rule f) (message m mu) t (D m) (G m) (fun k => Wide.peak k.2)
    (2^2301) Wide.nonempty vp (fun k => Wide.atoms k.2)
    (Job.extendPeak keySet matrices Wide.peak (2^2301) bundles.xs.length avg)
    (eventRate m mu f nd)

#print axioms populationPositive
#print axioms eventRate
#print axioms singleTable
#print axioms sharedTable
end
end LatticePost.Completion.Mode65
