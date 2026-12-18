import SequenceReports

/-! Bound the effect of a fatal draw on all later requests.
    The draw alphabet and rules are fixed for the entire sequence.
    The caps and release rates may differ from request to request. -/
namespace LatticePost.Reference.Signer.Sequence
open PointMass
variable {X α : Type} (xs : List X) (pad : X)

def fatal (rule : X → Event α) := total xs fun x => award failed (rule x)

theorem retryBound (rule : X → Event α) : total xs (fun x => retry (rule x)) ≤ xs.length := by
  refine Nat.le_trans ?_ (Nat.le_of_eq (Nat.mul_one _))
  rw [← constant]
  apply monotone
  intro x
  cases rule x with
  | none => simp [retry]
  | some v => cases v <;> simp [retry]

theorem jobBound (rule : X → Event α) (den : Nat)
    (rate : fatal xs rule * den ≤ xs.length) (k : Nat) :
    score xs pad failed rule k * den ≤ k * xs.length^k := by
  induction k with
  | zero => simp [score,tapes,total,paid,run,failed]
  | succ k ih =>
    rw [recurrence,Nat.add_mul,Nat.mul_right_comm _ (xs.length^k),
      Nat.mul_assoc _ (score _ _ _ _ _)]
    refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ rate)
      (Nat.mul_le_mul (retryBound xs rule) ih)) ?_
    rw [Nat.succ_mul,Nat.pow_succ,Nat.mul_comm (xs.length^k)]
    exact Nat.le_of_eq (by ac_rfl)

def nominal : List (Request X α) → Nat
  | [] => 0
  | q::qs => score xs pad released q.rule q.cap * xs.length^(limit qs) +
    xs.length^q.cap * nominal qs

def exposure : List (Request X α) → Nat
  | [] => 0
  | q::qs => q.cap*qs.length + exposure qs

theorem leNominal (qs : List (Request X α)) : count xs pad qs ≤ nominal xs pad qs := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    have h := survive xs pad q
    exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) ih) _

theorem maximum (qs : List (Request X α)) :
    nominal xs pad qs ≤ qs.length * xs.length^(limit qs) := by
  induction qs with
  | nil => simp [nominal]
  | cons q qs ih =>
    have h := accounted xs pad q.rule q.cap
    have le : score xs pad released q.rule q.cap ≤ xs.length^q.cap := by omega
    rw [nominal,limit,List.length_cons,Nat.pow_add]
    refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ le)
      (Nat.mul_le_mul_left _ ih)) ?_
    rw [Nat.succ_mul]
    exact Nat.le_of_eq (by ac_rfl)

theorem loss (qs : List (Request X α)) (den : Nat)
    (rate : ∀ q ∈ qs, fatal xs q.rule * den ≤ xs.length) :
    nominal xs pad qs * den ≤ count xs pad qs * den +
      exposure qs * xs.length^(limit qs) := by
  induction qs with
  | nil => simp [count,nominal]
  | cons q qs ih =>
    have tail := ih (fun p hp => rate p (List.mem_cons_of_mem _ hp))
    have stop := jobBound xs pad q.rule den (rate q (List.mem_cons_self ..)) q.cap
    let d := xs.length^q.cap
    let e := xs.length^(limit qs)
    let f := score xs pad failed q.rule q.cap
    let l := score xs pad live q.rule q.cap
    have sum : l+f=d := survive xs pad q
    have carry : d * (count xs pad qs * den) ≤ l * (count xs pad qs * den) +
        q.cap * qs.length * (d*e) := by
      have h := Nat.mul_le_mul stop
        (Nat.le_trans (leNominal xs pad qs) (maximum xs pad qs))
      rw [← sum,Nat.add_mul,sum]
      apply Nat.add_le_add_left
      change f * den * count xs pad qs ≤ q.cap * d * (qs.length * e) at h
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))
    have h := Nat.mul_le_mul_left d tail
    rw [Nat.mul_add] at h
    rw [nominal,count,limit,exposure,Nat.pow_add,Nat.add_mul,Nat.add_mul,Nat.add_mul]
    rw [Nat.mul_assoc d _ den,Nat.mul_assoc l _ den]
    have ee : d*(exposure qs*e) = exposure qs*(d*e) := by ac_rfl
    change d * (nominal xs pad qs * den) ≤ d * (count xs pad qs * den) +
      d * (exposure qs * e) at h
    rw [ee] at h
    dsimp only [d,e,l] at h carry ⊢
    omega

#print axioms loss

#print axioms jobBound
#print axioms leNominal
#print axioms maximum
end LatticePost.Reference.Signer.Sequence
