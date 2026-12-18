import SharedJob
import HonestYield44

/-! Exact single-attempt and capped repeated-attempt inequalities for
    the expanded-key ideal-table signing job in ML-DSA-44. -/
namespace LatticePost.Completion.Mode44
open PointMass (product total bit)
open Sign44 (Expand Digest seeds tables)
open Sign44 (bundles offsets honest marginal)
open Classical
noncomputable section
set_option exponentiation.threshold 90000
set_option maxHeartbeats 900000

def rule (f : Expand) (k : Key) := honest k.2 (secret k.1) f
def message (m : Job) (mu : Key → Digest) (k : Key) : Sign44.Msg :=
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
  exact Nat.mul_pos kp (Nat.mul_pos Sign44.tablePositive
    (Nat.pow_pos (Nat.mul_pos Sign44.nonempty vp)))

variable (m : Job) (mu : Key → Digest) (f : Expand)
  (nd : ∀ v, ((f v).val.map Prod.fst).Nodup)

theorem checkSame (k : Key) (v : Sign44.Seeds) (d : Sign44.Mask (Sign44.source m.idx)) :
    Sign44.check (w := W m) k.2 (secret k.1) f (lo m) d v =
    Sign44.check (w := W m) k.2 (secret k.1) (fun _ => f v) (lo m) d v := by
  simp only [Sign44.check]

include nd
theorem eventRate :
    Job.Rate 286 1000 (product keySet matrices).xs (bundles.xs.length*seeds.xs.length)
      (D m) (G m) (fun k => Job.events bundles.xs seeds.xs (rule f k) (message m mu k)) := by
  let draw := fun v => (⟨v,f v,nd v⟩ : Draw)
  refine Job.selectedRate (product keySet matrices).xs seeds.xs bundles.xs.length (D m) (G m)
    (fun v => successes m (draw v)) (fun k => Job.events bundles.xs seeds.xs (rule f k) (message m mu k))
    (fun v => gateCap m (draw v)) (fun v => singleAttempt m (draw v)) ?_
  intro k
  let atSeed := fun x v => bit (released m (draw v) k x)
  have e (d : Sign44.Bundle) (v : Sign44.Seeds) :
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
    286*G m*population 1 ≤ 1000*D m*completed m mu f 1 :=
  Job.sharedFirst _ bundles.xs seeds tables (rule f) (message m mu) _ _ (eventRate m mu f nd)

/-- Divide by 1000*(D+tG)*2^2280*population. Only the signing job reads
    the independent uniform challenge table, shared across all attempts. -/
theorem sharedTable (t : Nat) :
    2^2280 * (286*(t*G m)*population t) ≤
      1000*(D m+t*G m)*(2^2280*completed m mu f t + t*t*population t) := by
  have vp : 0 < seeds.xs.length := by rw [seeds.size]; exact Nat.pow_pos (by decide)
  have avg := Sign44.averagePeak
  rw [show Sign44.setups = matrices by rfl] at avg
  exact Job.sharedBatch (product keySet matrices).xs bundles.xs seeds tables
    (rule f) (message m mu) t (D m) (G m) (fun k => Sign44.peak k.2)
    (2^2280) Sign44.nonempty vp (fun k => Sign44.atoms k.2)
    (Job.extendPeak keySet matrices Sign44.peak (2^2280) bundles.xs.length avg)
    (eventRate m mu f nd)

#print axioms populationPositive
#print axioms eventRate
#print axioms singleTable
#print axioms sharedTable
end
end LatticePost.Completion.Mode44
