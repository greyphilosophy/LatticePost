import Bounded44

/-! Completion counts for a fixed key and fixed hash tables. Only a
    retry continues. A fatal error consumes its attempt and stops the job.
    The same-key mixture bound does not replace per-key rates by their mean. -/
namespace LatticePost.Completion
open PointMass

/-- The denominator for n trials is d^n. Unused tapes are padded. -/
def wins (d success retry : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => success * d^n + retry * wins d success retry n

theorem partition (s r f n : Nat) :
    wins (s+r+f) s r n + wins (s+r+f) f r n + r^n = (s+r+f)^n := by
  induction n with
  | zero => simp [wins]
  | succ n ih =>
    rw [wins,wins,Nat.pow_succ r, Nat.mul_comm (r^n),Nat.pow_succ (s+r+f)]
    have h := congrArg (r * ·) ih
    simp only [Nat.mul_add] at h
    rw [Nat.mul_comm ((s+r+f)^n),Nat.add_mul,Nat.add_mul,← h]
    ac_rfl

/-- Increasing the per-key chance of retry increases the probability of
    eventually succeeding, at fixed per-attempt success and tape count. -/
theorem monoRetry {d z r t : Nat} (le : r ≤ t) (n : Nat) :
    wins d z r n ≤ wins d z t n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add_left (Nat.mul_le_mul le ih) _

theorem swap (d s t r n : Nat) : wins d s r n * t = s * wins d t r n := by
  induction n with
  | zero => simp [wins]
  | succ n ih =>
    simp only [wins,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,ih]
    ac_rfl

variable {K : Type}

/-- If single-attempt success is at most g/d for each key, and the
    rest are retries, compare a whole job to one with g successful tapes.
    Keys may have zero success probability. -/
theorem commonGate (keys : List K) (s : K → Nat) (g d n : Nat)
    (cap : ∀ k, s k ≤ g) :
    total keys s * wins d g (d-g) n ≤
      total keys (fun k => wins d (s k) (d-s k) n) * g := by
  rw [scale,scale]
  apply monotone
  intro k
  rw [← swap]
  exact Nat.mul_le_mul_right _ (monoRetry (Nat.sub_le_sub_left (cap k) _) n)

/-- A convenient rational bound for very large budgets. -/
theorem geometric (g r n : Nat) :
    n * g * (g+r)^n ≤ ((g+r) + n * g) * wins (g+r) g r n := by
  have part : wins (g+r) g r n + r^n = (g+r)^n := by
    have zero (j : Nat) : wins (g+r) 0 r j = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => simp [wins,ih]
    simpa only [Nat.add_zero,zero] using partition g r 0 n
  have tail : ((g+r) + n*g) * r^n ≤ (g+r) * (g+r)^n := by
    clear part
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ,Nat.pow_succ,Nat.succ_mul,← Nat.add_assoc]
      have hh := Nat.mul_le_mul_right (g+r) ih
      rw [Nat.mul_assoc (g+r)] at hh
      refine Nat.le_trans ?_ hh
      rw [← Nat.mul_assoc,Nat.mul_right_comm _ (r^k) r, Nat.mul_right_comm _ (r^k) (g+r)]
      have v : ((g+r)+k*g+g)*r ≤ ((g+r)+k*g)*(g+r) := by
        rw [Nat.add_mul,Nat.mul_add]
        have := Nat.mul_le_mul_left g (show r ≤ g+r+k*g by omega)
        rw [Nat.mul_comm g (g+r+k*g)] at this
        omega
      exact Nat.mul_le_mul_right _ v
  rw [← part] at tail ⊢
  rw [Nat.add_mul, Nat.mul_add] at tail
  rw [Nat.mul_add,Nat.add_mul]
  omega

/-- Assume the one-attempt average covers a fraction a/b of the
    common gate count g. At least a/b of the gate-only completion rate
    survives mixtures, even if the first attempt reveals key information. -/
theorem mixture (keys : List K) (s : K → Nat) {a b g d : Nat} (n : Nat)
    (positive : 0 < g) (cap : ∀ k, s k ≤ g)
    (first : keys.length*a*g ≤ total keys s * b) :
    keys.length*a * wins d g (d-g) n ≤
      total keys (fun k => wins d (s k) (d-s k) n) * b := by
  apply Nat.le_of_mul_le_mul_right _ positive
  rw [Nat.mul_right_comm,Nat.mul_right_comm _ b]
  have le := Nat.mul_le_mul_right (wins d g (d-g) n) first
  rw [Nat.mul_right_comm _ b] at le
  exact Nat.le_trans le (Nat.mul_le_mul_right b (commonGate keys s g d n cap))

#print axioms mixture
end LatticePost.Completion

namespace LatticePost.Sign44
set_option exponentiation.threshold 40000
open PointMass Completion
noncomputable section

/-- A fixed request, retried only after the generic rejection. -/
def job (m : Msg) : Nat → FiniteTest
  | 0 => .stop false
  | n+1 => .sign m fun out => match out with
    | none => .stop false
    | some none => job m n
    | some (some _) => .stop true

def releasedCount : Result → Nat
  | some (some _) => 1
  | _ => 0

def retryCount : Result → Nat
  | some none => 1
  | _ => 0

theorem fixedJob (a : Matrix) (sk : Secrets) (g : Expansion) (m : Msg)
    (h : Oracle) (n : Nat) :
    transcript h (fun req test => total maskTapes.xs (fun x => test (run a sk g req h x)))
      (job m n) n =
    Completion.wins maskTapes.xs.length
      (trialCount a (relation a sk) g m h releasedCount)
      (trialCount a (relation a sk) g m h retryCount) n := by
  rw [← boundedLaw,← boundedLaw]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [job,transcript,Completion.wins,scale,← ih,scale,← plus]
    apply congrArg (total maskTapes.xs)
    funext x
    change transcript _ _ _ n = _
    cases e : run a sk g m h x with
    | none => simp [transcript,releasedCount,retryCount]
    | some o =>
      cases o <;> simp [transcript,releasedCount,retryCount]

#print axioms Completion.partition
#print axioms Completion.commonGate
#print axioms Completion.geometric
#print axioms fixedJob
end
end LatticePost.Sign44
