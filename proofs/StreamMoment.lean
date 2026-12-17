import StreamOverflow

/-! Integer exponential moments on independent, uniformly sampled finite words. -/
namespace LatticePost.Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

theorem sameSpace (a : Space X n) (b : Space X m) (test : X → Nat) :
    total a.xs test = total b.xs test := by
  classical
  have h : a.xs.Perm b.xs := by
    apply List.perm_iff_count.mpr
    intro i
    rw [a.once.count,b.once.count,if_pos (a.all i),if_pos (b.all i)]
  have eq (xs : List X) : total xs test = (xs.map test).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [total,ih]
  rw [eq,eq]
  exact (h.map test).sum_nat

variable {w : Nat} (p : Fin w → Bool) (r : Nat)

def moment (x : Tuple n w) := r ^ (List.ofFn x).countP p
def base := total (digits w).xs fun x => if p x then r else 1

theorem factor (n : Nat) : total (tuples n w).xs (moment p r) = (base p r)^n := by
  induction n with
  | zero =>
    unfold moment
    simp only [List.ofFn_zero,List.countP_nil,Nat.pow_zero,constant,Space.size,Nat.one_mul]
  | succ n ih =>
    let push := fun z : Fin w × Tuple n w => fun k : Fin (n+1) => Fin.cases (motive := fun _ => Fin w) z.1 z.2 k
    let pop := fun f : Tuple (n+1) w => (f 0, fun i : Fin n => f i.succ)
    let box := relabel (product (digits w) (tuples n w)) push pop
      (by intro z; rfl) (by intro f; funext i; cases i using Fin.cases <;> rfl)
    have cons (x : Fin w) (y : Tuple n w) :
        moment p r (push (x,y)) = (if p x then r else 1) * moment p r y := by
      simp only [moment,List.ofFn_succ (n := n),push,Fin.cases_zero,Fin.cases_succ,
        List.countP_cons,Nat.pow_add]
      split <;> simp [Nat.mul_comm]
    rw [sameSpace _ box]
    change total ((product (digits w) (tuples n w)).xs.map push) _ = _
    rw [sumMap,prodSum]
    simp only [cons,← scaleL,ih,← PointMass.scale]
    rw [Nat.pow_succ,Nat.mul_comm]
    rfl

theorem tailCount {n k bits cap : Nat} (hr : 0 < r) (rate : base p r ≤ cap)
    (cert : cap^n * 2^bits ≤ w^n * r^k) (f : Tuple n w → Nat)
    (ok : ∀ x, f x ≤ 1) (need : ∀ x, f x ≠ 0 → k ≤ (List.ofFn x).countP p) :
    total (tuples n w).xs f * 2^bits ≤ w^n := by
  have step (x : Tuple n w) : f x * r^k ≤ moment p r x := by
    by_cases h : f x = 0
    · simp [h]
    · rw [show f x = 1 by have := ok x; omega,Nat.one_mul]
      exact Nat.pow_le_pow_right hr (need x h)
  have h := monotone (tuples n w).xs step
  rw [← PointMass.scale,factor] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := k) hr)
  rw [Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans h (Nat.pow_le_pow_left rate n))) cert

theorem meanCount (xs : List X) (f : X → Nat) (bits : Nat) (pos : 0 < xs.length)
    (h : total xs f * 2^bits ≤ xs.length) :
    avg xs (fun x => (Nat.cast (f x) : R)) ≤ (Nat.cast (2^bits : Nat) : R)⁻¹ := by
  have eq (ys : List X) : sum ys (fun x => (Nat.cast (f x) : R)) = Nat.cast (total ys f) := by
    induction ys with
    | nil => simp [sum,total,Semiring.natCast_zero]
    | cons x ys ih =>
      change Nat.cast (f x) + sum ys _ = _
      rw [ih,total,Semiring.natCast_add]
  unfold avg
  rw [eq]
  have le := natLe (R := R) h
  rw [Semiring.natCast_mul] at le
  have a := OrderedRing.mul_le_mul_of_nonneg_left le (nonnegInv xs.length)
  rw [cancelInv _ pos,← Semiring.mul_assoc] at a
  have b := OrderedRing.mul_le_mul_of_nonneg_right a (nonnegInv (2^bits))
  rw [Semiring.mul_assoc,CommSemiring.mul_comm (Nat.cast (2^bits : Nat) : R),
    cancelInv _ (Nat.pow_pos (by decide)),Semiring.one_mul,Semiring.mul_one] at b
  exact b

#print axioms factor
#print axioms tailCount
#print axioms meanCount
end
end LatticePost.Stream
