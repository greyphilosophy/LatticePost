import JobRates

/-! Average the shared-table correction over expanded setup. There are
    no outside queries. The digest can vary with the setup. -/
namespace LatticePost.Completion.Job
variable {num den : Nat}
open PointMass
open ClassicalGame (Table Rules Atom score scaleL gap ways)
variable {K X V A M O : Type} {n m : Nat}
variable (keys : List K) (ds : List A) (vs : Space V m) (hs : Space (Table X V) n)
    (r : K → Rules X V A M O) (msg : K → M)

def population (keys : List K) (ds : List A) (vs : Space V m)
    (_hs : Space (Table X V) n) (t : Nat) :=
  keys.length * (n * ways ds vs.xs t)

def successes (t : Nat) := total keys (fun k => count ds vs.xs hs.xs (r k) (msg k) t)

variable [DecidableEq X] [DecidableEq V]

omit [DecidableEq V] in
theorem sharedFirst (D G : Nat)
    (rates : Rate num den keys (ds.length*vs.xs.length) D G
      (fun k => events ds vs.xs (r k) (msg k))) :
    num*G*population keys ds vs hs 1 ≤ den*D*successes keys ds vs hs r msg 1 := by
  unfold population ways successes
  simp only [firstExact,← scaleL,Nat.pow_one]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul_left n rates.average) (Nat.le_of_eq (by ac_rfl)))

private theorem applyPeak {u v H W t p N L E : Nat} (pos : 0 < L)
    (limit : v*L ≤ u*L + p*(H*(W*(t*t)))) (avg : p*E ≤ N*L) :
    E*v ≤ E*u + t*t*(N*(H*W)) := by
  apply Nat.le_of_mul_le_mul_right _ pos
  have h := Nat.mul_le_mul_left E limit
  rw [← Nat.mul_assoc E v,Nat.mul_add,← Nat.mul_assoc E u,← Nat.mul_assoc E p,
    Nat.mul_comm E p] at h
  rw [Nat.add_mul]
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_right _ avg)
    (Nat.le_of_eq (by ac_rfl))) _)

theorem tableLoss (t : Nat) (peak : K → Nat) (E : Nat) (pos : 0 < ds.length)
    (atoms : ∀ k u, Atom ds ((r k).point u) (peak k))
    (avg : total keys peak * E ≤ keys.length*ds.length) :
    E*(n * complete keys (ds.length*vs.xs.length)
      (fun k => events ds vs.xs (r k) (msg k)) t) ≤
      E*successes keys ds vs hs r msg t + t*t*population keys ds vs hs t := by
  let ideal := fun k => wins (ds.length*vs.xs.length) (events ds vs.xs (r k) (msg k))
    (ds.length*vs.xs.length-events ds vs.xs (r k) (msg k)) t
  let actual := fun k => count ds vs.xs hs.xs (r k) (msg k) t
  have each (k) : (n*ideal k)*ds.length ≤ actual k*ds.length +
      peak k*(n*(ways ds vs.xs t*(t*t))) := by
    have h := ClassicalGame.fixedSetup hs vs ds (r k) (peak k) (atoms k) (stopOnRelease (msg k) t)
      0 t (fit _ _)
    rw [funext (freshScore ds vs.xs (r k) (msg k) t),constant,hs.size,
      Nat.mul_zero,Nat.zero_add] at h
    change gap (actual k) (n*ideal k) * ds.length ≤ _ at h
    have l : n*ideal k ≤ actual k + gap (actual k) (n*ideal k) := by unfold gap; omega
    refine Nat.le_trans (Nat.mul_le_mul_right ds.length l) ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_trans h (Nat.le_of_eq (by ac_rfl))) _
  have summed := monotone keys each
  rw [← scale,← scaleL,plus,← scale,← scale] at summed
  exact applyPeak pos summed avg

theorem sharedBatch (t D G : Nat) (peak : K → Nat) (E : Nat)
    (pos : 0 < ds.length) (vpos : 0 < vs.xs.length)
    (atoms : ∀ k u, Atom ds ((r k).point u) (peak k))
    (avg : total keys peak * E ≤ keys.length*ds.length)
    (rates : Rate num den keys (ds.length*vs.xs.length) D G
      (fun k => events ds vs.xs (r k) (msg k))) :
    E*(num*(t*G)*population keys ds vs hs t) ≤
      den*(D+t*G)*(E*successes keys ds vs hs r msg t + t*t*population keys ds vs hs t) := by
  have h := averageGeometric keys _ _ _ _ (Nat.mul_pos pos vpos) rates
    (fun k => eventCap ds vs.xs (r k) (msg k)) t
  have lower := Nat.mul_le_mul_left (E*n) h
  have upper := Nat.mul_le_mul_left (den*(D+t*G)) (tableLoss keys ds vs hs r msg t peak E pos atoms avg)
  refine Nat.le_trans ?_ upper
  unfold population ways
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans lower (Nat.le_of_eq (by ac_rfl)))

#print axioms sharedFirst
#print axioms tableLoss
#print axioms sharedBatch
end LatticePost.Completion.Job
