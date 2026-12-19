import JobCounts

/-! Convert the selected-offset bounds to the bundled-tape denominator,
    retaining one fixed key for the whole job. -/
namespace LatticePost.Completion.Job
variable {num den : Nat}
open PointMass
open ClassicalGame (scaleL prodSum)
variable {K V : Type}

/-- C is the number of bundled draws including the independent seed.
    G/D is the probability of the interval gate in the selected profile. -/
structure Rate (num den : Nat) (keys : List K) (C D G : Nat) (s : K → Nat) : Prop where
  bound : ∀ k, D * s k ≤ C*G
  average : keys.length * num * G * C ≤ den * D * total keys s

theorem selectedRate (keys : List K) (vs : List V) (L D G : Nat)
    (f : V → K → Nat) (s : K → Nat)
    (bound : ∀ v k, f v k ≤ G)
    (mean : ∀ v, keys.length * num * G ≤ total keys (f v)*den)
    (eq : ∀ k, D * s k = L * total vs (fun v => f v k)) :
    Rate num den keys (L*vs.length) D G s := by
  constructor
  · intro k
    rw [eq,Nat.mul_assoc,← constant vs]
    exact Nat.mul_le_mul_left L (monotone vs (fun v => bound v k))
  · have h := monotone vs mean
    rw [constant,← scale,commute vs keys f] at h
    have e : D * total keys s = L * total keys (fun k => total vs (fun v => f v k)) := by
      rw [scaleL,scaleL]
      exact congrArg (total keys) (funext eq)
    rw [Nat.mul_assoc den D,e]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul_left L h) (Nat.le_of_eq (by ac_rfl)))

theorem extendPeak {A B : Type} {n m : Nat} (a : Space A n) (b : Space B m)
    (p : B → Nat) (E L : Nat) (avg : total b.xs p * E < b.xs.length * L) :
    total (product a b).xs (fun u => p u.2) * E ≤ (product a b).xs.length * L := by
  rw [prodSum]
  change total a.xs (fun _ => total b.xs p) * E ≤ _
  rw [constant,Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt avg)) ?_
  rw [a.size,b.size,(product a b).size,Nat.mul_assoc]
  exact Nat.le_refl _

def complete (keys : List K) (C : Nat) (s : K → Nat) (t : Nat) :=
  total keys (fun k => wins C (s k) (C-s k) t)

theorem fixedGeometric {C D G s : Nat} (cap : D*s ≤ C*G) (le : s ≤ C) (t : Nat) :
    (D*s)*(t*C^t) ≤ ((D+t*G)*C)*wins C s (C-s) t := by
  have h := geometric s (C-s) t
  rw [Nat.add_sub_of_le le] at h
  have h' : D*(C+t*s) ≤ (D+t*G)*C := by
    rw [Nat.mul_add,Nat.add_mul,Nat.mul_left_comm D t]
    exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_left t cap)
      (Nat.le_of_eq (by ac_rfl))) _
  refine Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul_left D h) ?_)
  rw [← Nat.mul_assoc D]
  exact Nat.mul_le_mul_right _ h'

theorem averageGeometric (keys : List K) (C D G : Nat) (s : K → Nat)
    (pos : 0 < C) (rates : Rate num den keys C D G s) (le : ∀ k, s k ≤ C) (t : Nat) :
    num*(t*G)*(keys.length*C^t) ≤ den*(D+t*G)*complete keys C s t := by
  have sum := monotone keys (fun k => fixedGeometric (rates.bound k) (le k) t)
  rw [← scale,← scaleL,← scaleL] at sum
  have h := Nat.mul_le_mul_right (t*C^t) rates.average
  apply Nat.le_of_mul_le_mul_right _ pos
  refine Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h ?_)
  rw [Nat.mul_assoc den D, Nat.mul_assoc den]
  unfold complete
  exact Nat.le_trans (Nat.mul_le_mul_left den sum) (Nat.le_of_eq (by ac_rfl))

#print axioms selectedRate
#print axioms averageGeometric
end LatticePost.Completion.Job
