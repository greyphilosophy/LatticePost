import YieldNumbers

/-! A batch lower bound for arbitrary sequences of successful expansions.
    The key is kept fixed during all attempts and averaged only afterwards.
    Unavailable buffer schedules may be discarded in their entirety. -/
namespace LatticePost.Completion
open PointMass
open ClassicalGame (scaleL)

variable {K C : Type}

/-- s c k of d equally likely offset choices succeed for challenge c
    and setup k. The tail pads all remaining choices on early completion. -/
def firstHit (d : Nat) (s : C → K → Nat) (k : K) : List C → Nat
  | [] => 0
  | c::cs => s c k * d^cs.length + (d - s c k) * firstHit d s k cs

theorem sequenceBound {num den : Nat} (keys : List K) (d g : Nat) (s : C → K → Nat)
    (cap : ∀ c k, s c k ≤ g)
    (mean : ∀ c, keys.length * num * g ≤ total keys (s c) * den)
    (cs : List C) :
    keys.length * num * wins d g (d-g) cs.length ≤
      total keys (fun k => firstHit d s k cs) * den := by
  induction cs with
  | nil => simp [firstHit,wins,constant]
  | cons c cs ih =>
    simp only [List.length_cons,wins,firstHit,plus,Nat.mul_add,Nat.add_mul]
    apply Nat.add_le_add
    · rw [← Nat.mul_assoc,← scale, Nat.mul_right_comm (total keys (s c))]
      exact Nat.mul_le_mul_right _ (mean c)
    · have one := Nat.mul_le_mul_left (d-g) ih
      rw [Nat.mul_left_comm (d-g) (keys.length*num), ← Nat.mul_assoc (d-g) _ den] at one
      apply Nat.le_trans one
      apply Nat.mul_le_mul_right
      rw [scaleL]
      apply monotone
      intro k
      exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (cap c k) _)

variable {B : Type}

/-- The good schedules need not be independent of each other or uniform
    on challenge sequences. The same setup and offset laws must be valid
    conditional on each good schedule. The only use of the other schedules
    is nonnegativity of their success count. -/
theorem schedules {num den : Nat} (keys : List K) (d g n : Nat) (s : C → K → Nat)
    (cap : ∀ c k, s c k ≤ g)
    (mean : ∀ c, keys.length * num * g ≤ total keys (s c) * den)
    (tapes : List B) (good : B → Bool) (seq : B → List C) (outcome : B → Nat)
    (law : ∀ t, good t = true → (seq t).length = n ∧
      total keys (fun k => firstHit d s k (seq t)) ≤ outcome t) :
    total tapes (fun t => bit (good t = true)) * (keys.length * num * wins d g (d-g) n) ≤
    total tapes outcome * den := by
  rw [scale,scale]
  apply monotone
  intro t
  cases b : good t with
  | false => simp [bit]
  | true =>
    simp only [bit,if_true,Nat.one_mul]
    obtain ⟨len,win⟩ := law t b
    have bound := sequenceBound keys d g s cap mean (seq t)
    rw [len] at bound
    exact Nat.le_trans bound (Nat.mul_le_mul_right _ win)

/-- A union bound over fixed slots. Sharing one expansion table
    across repeated seeds does not require independent failures. -/
theorem keptCount (tapes : List B) (slots : List C) (good : B → Bool)
    (fails : C → B → Nat) (scale : Nat)
    (bad : ∀ t, good t = false → 1 ≤ total slots (fun c => fails c t))
    (cost : ∀ c, total tapes (fails c) * scale ≤ tapes.length) :
    tapes.length * (scale - slots.length) ≤
      total tapes (fun t => bit (good t = true)) * scale := by
  have one : tapes.length * 1 ≤ total tapes (fun t => bit (good t = true)) +
      total tapes (fun t => total slots (fun c => fails c t)) := by
    rw [← constant,← plus]
    apply monotone
    intro t
    cases h : good t with
    | false => simpa [bit] using bad t h
    | true => simp [bit]
  rw [Nat.mul_one,commute tapes slots] at one
  have all : total slots (fun c => total tapes (fun x => fails c x)) * scale ≤ slots.length * tapes.length := by
    rw [PointMass.scale,← constant]
    exact monotone _ cost
  have mult := Nat.mul_le_mul_right scale one
  rw [Nat.add_mul] at mult
  rw [Nat.mul_sub,Nat.mul_comm tapes.length slots.length]
  omega

/-- A common dyadic tail per slot, allowing both mask and expansion
    exhaustion. The 65-mode rate is deliberately rounded upwards. -/
theorem fail44 : 2^415 * (2^433+2^416) ≤ 2^416*2^433 := by decide +kernel
theorem fail65 : 2^308 * (2^321+2^309) ≤ 2^309*2^321 := by decide +kernel
theorem retained : 2^128*2^287 ≤ 2^415 ∧ 2^128*2^180 ≤ 2^308 := by decide +kernel

#print axioms sequenceBound
#print axioms schedules
#print axioms keptCount
#print axioms fail44
#print axioms fail65
#print axioms retained
end LatticePost.Completion
