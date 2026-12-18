import SharedJob

/-! Keep the geometric term when averaging a single job over the
    shared table. Clearing both denominators before applying the
    mixture lemma avoids division and any rounding of the gate. -/
namespace LatticePost.Completion.Job
variable {num den : Nat}
open PointMass
open ClassicalGame (Table Rules Atom ways scaleL)

theorem rescale (a d s r t : Nat) :
    wins (a*d) (a*s) (a*r) t = a^t * wins d s r t := by
  induction t with
  | zero => simp [wins]
  | succ t ih =>
    rw [wins,wins,ih,Nat.mul_pow,Nat.pow_succ a,Nat.mul_add]
    ac_rfl

variable {K X V A M O : Type} {n m : Nat}

theorem chord (keys : List K) (C D G : Nat) (s : K → Nat)
    (pos : 0 < C) (gp : 0 < G) (rates : Rate num den keys C D G s) (t : Nat) :
    num * wins D G (D-G) t * (keys.length * C^t) ≤
      den * D^t * complete keys C s t := by
  have avg : keys.length*num*(C*G) ≤ total keys (fun k => D*s k)*den := by
    rw [← scaleL]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans rates.average (Nat.le_of_eq (by ac_rfl)))
  have h := mixture keys (fun k => D*s k) (d := D*C) t (Nat.mul_pos pos gp) rates.bound avg
  have step (k : K) :
      wins (D*C) (D*s k) (D*C-D*s k) t = D^t * wins C (s k) (C-s k) t := by
    rw [← Nat.mul_sub,rescale]
  simp only [step,← scaleL] at h
  rw [Nat.mul_comm D C,← Nat.mul_sub,rescale] at h
  unfold complete
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

variable [DecidableEq X] [DecidableEq V]

theorem geometricTable (keys : List K) (ds : List A) (vs : Space V m)
    (hs : Space (Table X V) n) (r : K → Rules X V A M O) (msg : K → M)
    (t D G : Nat) (peak : K → Nat) (E : Nat)
    (pos : 0 < ds.length) (vpos : 0 < vs.xs.length) (gp : 0 < G)
    (atoms : ∀ k u, Atom ds ((r k).point u) (peak k))
    (avg : total keys peak * E ≤ keys.length*ds.length)
    (rates : Rate num den keys (ds.length*vs.xs.length) D G
      (fun k => events ds vs.xs (r k) (msg k))) :
    E*(num*wins D G (D-G) t*population keys ds vs hs t) ≤
      den*D^t*(E*successes keys ds vs hs r msg t + t*t*population keys ds vs hs t) := by
  have h := chord keys _ _ _ _ (Nat.mul_pos pos vpos) gp rates t
  have lower := Nat.mul_le_mul_left (E*n) h
  have upper := Nat.mul_le_mul_left (den*D^t) (tableLoss keys ds vs hs r msg t peak E pos atoms avg)
  refine Nat.le_trans ?_ upper
  unfold population ways
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans lower (Nat.le_of_eq (by ac_rfl)))

#print axioms rescale
#print axioms chord
#print axioms geometricTable
end LatticePost.Completion.Job
