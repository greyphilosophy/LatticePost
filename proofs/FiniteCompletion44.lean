import Geometric44
import WordJobs44

/-! A finite-buffer lower bound using a uniform table of 248-byte
    index strings, with arbitrary fixed signs at each seed. This bound
    conservatively discards tables having any short expansion. -/
namespace LatticePost.Completion.Mode44
open Sign44
open PointMass (total bit tuples scale monotone constant product Space)
open ClassicalGame (scaleL)
open Classical
noncomputable section
set_option maxHeartbeats 950000
set_option exponentiation.threshold 90000

abbrev IndexTable := Sign44.Seeds → Chunk
abbrev SignsTable := Sign44.Seeds → Signs

variable {n : Nat} (es : Space IndexTable n) (signs : SignsTable)

def completeTable (e : IndexTable) := full (boundedExpansion signs e)

def usableTables := total es.xs (fun e => bit (completeTable signs e))

theorem entryCount (v : Sign44.Seeds) :
    total es.xs (fun e => bit (expand (signs v) (e v) = none)) * 2^433 ≤ es.xs.length := by
  let chunks := tuples 248 256
  let f (x) := bit (expand (signs v) x = none)
  have e := ClassicalGame.exchangeCount es chunks [] (fun _ => 1) (by intro _ _ _; rfl)
    v (by simp) (fun x _ => f x)
  simp only [ClassicalGame.weighted,Nat.one_mul,constant,← scaleL,chunks.size] at e
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 256^248 by decide +kernel)
  rw [← Nat.mul_assoc,e,Nat.mul_assoc,Nat.mul_comm (256^248)]
  exact Nat.mul_le_mul_left _ (shortCount (signs v))

theorem tableFraction :
    es.xs.length*(2^177-1) ≤ usableTables es signs*2^177 := by
  let miss := fun v (e : IndexTable) => bit (expand (signs v) (e v) = none)
  have cover (e : IndexTable) :
      1 ≤ bit (completeTable signs e) + total seeds.xs (fun v => miss v e) := by
    by_cases ok : completeTable signs e
    · simp [bit,ok]
    obtain ⟨v,bad⟩ := Classical.not_forall.mp ok
    have short : expand (signs v) (e v) = none := by
      change ¬(expand (signs v) (e v)).isSome = true at bad
      cases h : expand (signs v) (e v) <;> simp [h] at bad ⊢
    have one : miss v e = 1 := if_pos short
    exact Nat.le_trans (Nat.le_of_eq one.symm) (Nat.le_trans
      (PointMass.termLe seeds.xs (fun t => miss t e) (seeds.all v)) (Nat.le_add_left _ _))
  have h := monotone es.xs cover
  rw [constant,Nat.mul_one,PointMass.plus,PointMass.commute es.xs seeds.xs] at h
  have u := monotone seeds.xs (entryCount es signs)
  rw [← scale,constant,seeds.size,show 2^433 = (2^177:Nat)*256^32 by decide +kernel,
    ← Nat.mul_assoc,Nat.mul_comm (256^32)] at u
  have bound := Nat.le_of_mul_le_mul_right u (by decide +kernel : 0 < 256^32)
  unfold usableTables miss at *
  omega

theorem distinct (e : IndexTable) (ok : completeTable signs e) :
    ∀ v, (((extend (boundedExpansion signs e)) v).val.map Prod.fst).Nodup := by
  intro v
  have h := ok v
  simp only [boundedExpansion] at h
  cases eq : expand (signs v) (e v) with
  | none => simp [eq] at h
  | some c =>
    simp only [extend,boundedExpansion,eq,Option.getD_some]
    exact (Reference.Ball.challenge44 _ _ c eq).1

def wordCount (m : Job) (mu : Key → Digest) (g : Expansion) (t : Nat) :=
  total (product keySet matrices).xs (fun k => total tables.xs (fun h =>
    finiteScore k.2 (secret k.1) g (message m mu k) h t))

theorem counted (m : Job) (mu : Key → Digest) (g : Expansion) (ok : full g) (t : Nat) :
    kept m.idx ^ t * completed m mu (extend g) t ≤ coins^t * wordCount m mu g t := by
  rw [completed,Job.successes,wordCount,scaleL,scaleL]
  apply monotone
  intro k
  rw [Job.count,scaleL,scaleL]
  apply monotone
  intro h
  exact wordJob k.2 (secret k.1) g (message m mu k) h ok t

def finiteWins (m : Job) (mu : Key → Digest) (t : Nat) :=
  total es.xs (fun e => wordCount m mu (boundedExpansion signs e) t)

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
    (usableTables es signs * kept m.idx^t) * (2^2280*(286*(t*G m)*population t)) ≤
      (1000*(D m+t*G m)*2^2280*coins^t) * finiteWins es signs m mu t +
      (usableTables es signs * kept m.idx^t) * (1000*(D m+t*G m)*(t*t*population t)) := by
  refine sumSchedules es.xs (completeTable signs) _ _ _ _ _
    (fun e => wordCount m mu (boundedExpansion signs e) t)
    (fun e => completed m mu (extend (boundedExpansion signs e)) t) ?_ ?_
  · intro e ok
    have h := sharedTable m mu _ (distinct signs e ok) t
    rw [Nat.mul_add (1000*(D m+t*G m)),← Nat.mul_assoc _ (2^2280)] at h
    exact h
  · intro e ok; exact counted m mu _ ok t

/-- Retain the exact geometric factor also in the finite-tape estimate. -/
theorem finiteGeometric (m : Job) (mu : Key → Digest) (t : Nat) :
    (usableTables es signs * kept m.idx^t) * (2^2280*(286*wins (D m) (G m) (D m-G m) t*population t)) ≤
      (1000*D m^t*2^2280*coins^t) * finiteWins es signs m mu t +
      (usableTables es signs * kept m.idx^t) * (1000*D m^t*(t*t*population t)) := by
  refine sumSchedules es.xs (completeTable signs) _ _ _ _ _
    (fun e => wordCount m mu (boundedExpansion signs e) t)
    (fun e => completed m mu (extend (boundedExpansion signs e)) t) ?_ ?_
  · intro e ok
    have h := geometricTable m mu _ (distinct signs e ok) t
    rw [Nat.mul_add (1000*D m^t),← Nat.mul_assoc _ (2^2280)] at h
    exact h
  · intro e ok; exact counted m mu _ ok t

theorem finiteFirst (m : Job) (mu : Key → Digest) :
    (usableTables es signs * kept m.idx^1) * (286*G m*population 1) ≤
      (1000*D m*coins^1) * finiteWins es signs m mu 1 := by
  have h := sumSchedules es.xs (completeTable signs) (286*G m*population 1)
    0 (1000*D m) (kept m.idx^1) (coins^1)
    (fun e => wordCount m mu (boundedExpansion signs e) 1)
    (fun e => completed m mu (extend (boundedExpansion signs e)) 1)
    (fun e ok => by rw [Nat.add_zero]; exact singleTable m mu _ (distinct signs e ok))
    (fun _ ok => counted m mu _ ok 1)
  rw [Nat.mul_zero,Nat.add_zero] at h
  exact h

#print axioms tableFraction
#print axioms counted
#print axioms finiteFirst
#print axioms finiteBound
#print axioms finiteGeometric
end
end LatticePost.Completion.Mode44
