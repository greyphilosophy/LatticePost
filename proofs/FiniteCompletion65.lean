import WordJobs65

/-! Fixed sign prefixes, one shared finite expansion table, a separate
    ideal commitment oracle and fresh independent private words.
    Charge any table with even one short entry as a loss. -/
namespace LatticePost.Completion.Mode65
open PointMass Transform ClassicalGame Classical
open Wide (bundles)
noncomputable section
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 90000

abbrev IndexTable := Reference.Expansion.Table Seeds
variable {n : Nat} (es : Space IndexTable n) (aux : Stream.Aux)

def completeTable (e : IndexTable) := full (Stream.putIndices aux e)

def usableTables := total es.xs (fun e => bit (completeTable aux e))

theorem tableFraction :
    es.xs.length*(2^41-1) ≤ usableTables es aux*2^41 := by
  let bad := fun e : IndexTable =>
    Reference.Setup.indicator (∃ v, Stream.bad (Stream.putIndices aux e) v)
  have sum : usableTables es aux + total es.xs bad = es.xs.length := by
    rw [usableTables,← PointMass.plus,← Nat.mul_one es.xs.length,← constant]
    apply congrArg (total es.xs)
    funext e
    by_cases ok : completeTable aux e
    · have good : ¬∃ v, Stream.bad (Stream.putIndices aux e) v := by
        rintro ⟨v,h⟩
        rw [ok v] at h
        contradiction
      simp [bad,bit,Reference.Setup.indicator,ok,good]
    · have short : ∃ v, Stream.bad (Stream.putIndices aux e) v := by
        obtain ⟨v,h⟩ := Classical.not_forall.mp ok
        exact ⟨v,by simpa using h⟩
      simp [bad,bit,Reference.Setup.indicator,ok,short]
  have tail : total es.xs bad * 2^41 ≤ es.xs.length := by
    rw [es.size]
    exact Reference.Expansion.all65 es aux
  omega

theorem distinct (e : IndexTable) (ok : completeTable aux e) :
    ∀ v, ((Stream.expansion (Stream.putIndices aux e) v).val.map Prod.fst).Nodup := by
  intro v
  have h := ok v
  have filled : (Stream.sample (Stream.ballTape (Stream.putIndices aux e) v) 248).length = 49 := by
    simpa [Stream.bad] using h
  rw [Stream.expansion,Stream.expandTape,dif_pos filled]
  dsimp only
  exact (Reference.Ball.challenge65 (Stream.ballTape (Stream.putIndices aux e) v) 248).1

def wordCount (m : Job) (mu : Key → Digest) (g : Stream.Aux) (t : Nat) :=
  total (product keySet matrices).xs (fun k => total tables.xs (fun h =>
    finiteScore k.2 (secret k.1) g (message m mu k) h t))

theorem counted (m : Job) (mu : Key → Digest) (g : Stream.Aux) (ok : full g) (t : Nat) :
    kept m.idx ^ t * completed m mu (Stream.expansion g) t ≤ coins^t * wordCount m mu g t := by
  rw [completed,Job.successes,wordCount,scaleL,scaleL]
  apply monotone
  intro k
  rw [Job.count,scaleL,scaleL]
  apply monotone
  intro h
  exact wordJob k.2 (secret k.1) g (message m mu k) h ok t

def finiteWins (m : Job) (mu : Key → Digest) (t : Nat) :=
  total es.xs (fun e => wordCount m mu (Stream.putIndices aux e) t)

private theorem sumSchedules {X : Type} (xs : List X) (valid : X → Prop) [DecidablePred valid]
    (lhs fee mult U C : Nat) (real ideal : X → Nat)
    (estimate : ∀ x, valid x → lhs ≤ mult * ideal x + fee)
    (compare : ∀ x, valid x → U * ideal x ≤ C * real x) :
    (total xs (fun x => bit (valid x)) * U) * lhs ≤
    (mult*C) * total xs real + (total xs (fun x => bit (valid x)) * U) * fee := by
  rw [scale,scale,scaleL,scale,← PointMass.plus]
  apply monotone
  intro x
  by_cases ok : valid x
  · rw [bit,if_pos ok,Nat.one_mul]
    refine Nat.le_trans (Nat.mul_le_mul_left U (estimate x ok)) ?_
    rw [Nat.mul_add,Nat.mul_left_comm U mult,Nat.mul_assoc mult C]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left mult (compare x ok)) _
  · simp [bit,ok]

/-- The fraction of the full sample space charged on the left is
    usableTables/es.length times (kept/maskTapes.length)^t. -/
theorem finiteBound (m : Job) (mu : Key → Digest) (t : Nat) :
    (usableTables es aux * kept m.idx^t) * (2^2301*(256*(t*G m)*population t)) ≤
      (1000*(D m+t*G m)*2^2301*coins^t) * finiteWins es aux m mu t +
      (usableTables es aux * kept m.idx^t) * (1000*(D m+t*G m)*(t*t*population t)) := by
  refine sumSchedules es.xs (completeTable aux) _ _ _ _ _
    (fun e => wordCount m mu (Stream.putIndices aux e) t)
    (fun e => completed m mu (Stream.expansion (Stream.putIndices aux e)) t) ?_ ?_
  · intro e ok
    have h := sharedTable m mu _ (distinct aux e ok) t
    rw [Nat.mul_add (1000*(D m+t*G m)),← Nat.mul_assoc _ (2^2301)] at h
    exact h
  · intro e ok; exact counted m mu _ ok t

/-- Retain the exact geometric factor also in the finite-tape estimate. -/
theorem finiteGeometric (m : Job) (mu : Key → Digest) (t : Nat) :
    (usableTables es aux * kept m.idx^t) * (2^2301*(256*wins (D m) (G m) (D m-G m) t*population t)) ≤
      (1000*D m^t*2^2301*coins^t) * finiteWins es aux m mu t +
      (usableTables es aux * kept m.idx^t) * (1000*D m^t*(t*t*population t)) := by
  refine sumSchedules es.xs (completeTable aux) _ _ _ _ _
    (fun e => wordCount m mu (Stream.putIndices aux e) t)
    (fun e => completed m mu (Stream.expansion (Stream.putIndices aux e)) t) ?_ ?_
  · intro e ok
    have h := geometricTable m mu _ (distinct aux e ok) t
    rw [Nat.mul_add (1000*D m^t),← Nat.mul_assoc _ (2^2301)] at h
    exact h
  · intro e ok; exact counted m mu _ ok t

theorem finiteFirst (m : Job) (mu : Key → Digest) :
    (usableTables es aux * kept m.idx^1) * (256*G m*population 1) ≤
      (1000*D m*coins^1) * finiteWins es aux m mu 1 := by
  have h := sumSchedules es.xs (completeTable aux) (256*G m*population 1)
    0 (1000*D m) (kept m.idx^1) (coins^1)
    (fun e => wordCount m mu (Stream.putIndices aux e) 1)
    (fun e => completed m mu (Stream.expansion (Stream.putIndices aux e)) 1)
    (fun e ok => by rw [Nat.add_zero]; exact singleTable m mu _ (distinct aux e ok))
    (fun _ ok => counted m mu _ ok 1)
  rw [Nat.mul_zero,Nat.add_zero] at h
  exact h

#print axioms tableFraction
#print axioms counted
#print axioms finiteFirst
#print axioms finiteBound
#print axioms finiteGeometric
end
end LatticePost.Completion.Mode65
