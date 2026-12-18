import GuardMean

/-! A first-attempt upper bound averaged over the table gives a
    geometric upper bound for the capped job. Each individual table may
    have a different release count. Fatal events cannot help completion. -/
namespace LatticePost.Completion.Guard
open PointMass
open ClassicalGame (scaleL)

theorem complement {s d : Nat} (le : s ≤ d) (t : Nat) :
    wins d s (d-s) t + (d-s)^t = d^t := by
  induction t with
  | zero => simp [wins]
  | succ n ih =>
    rw [wins,Nat.pow_succ (d-s),Nat.mul_comm ((d-s)^n) (d-s),Nat.add_assoc,← Nat.mul_add,ih,
        ← Nat.add_mul,Nat.add_sub_of_le le,Nat.mul_comm d (d^n),Nat.pow_succ]

theorem noRelease {X : Type} (xs : List X) (s : X → Nat) (d D G : Nat)
    (fit : ∀ x, s x ≤ d) (gate : G ≤ D)
    (mean : D * total xs s ≤ xs.length*d*G) (t : Nat) :
    (xs.length*d^t)*(D-G)^t ≤ D^t * total xs (fun x => (d-s x)^t) := by
  have all : total xs s + total xs (fun x => d-s x) = xs.length*d := by
    rw [← plus,← constant]
    exact congrArg (total xs) (funext fun x => Nat.add_sub_of_le (fit x))
  have loss : xs.length*(d*(D-G)) ≤ total xs (fun x => D*(d-s x)) := by
    rw [← scaleL,← Nat.mul_assoc]
    have h := congrArg (D * ·) all
    dsimp only at h
    rw [Nat.mul_add,Nat.mul_comm D (xs.length*d)] at h
    have g := congrArg (xs.length*d * ·) (Nat.add_sub_of_le gate)
    dsimp only at g
    rw [Nat.mul_add] at g
    omega
  have e := averagePower xs _ _ loss t
  simp only [Nat.mul_pow,← scaleL] at e
  rw [Nat.mul_assoc]
  exact e

theorem cap {X : Type} (xs : List X) (s r : X → Nat) (d D G : Nat)
    (fit : ∀ x, s x + r x ≤ d) (gate : G ≤ D)
    (mean : D * total xs s ≤ xs.length*d*G) (t : Nat) :
    D^t * total xs (fun x => wins d (s x) (r x) t) ≤
      (xs.length*d^t) * wins D G (D-G) t := by
  have le (x) := Nat.le_trans (Nat.le_add_right _ _) (fit x)
  have bound := noRelease xs s d D G le gate mean t
  have part : total xs (fun x => wins d (s x) (d-s x) t) +
      total xs (fun x => (d-s x)^t) = xs.length*d^t := by
    rw [← plus,← constant]
    exact congrArg (total xs) (funext fun x => complement (le x) t)
  have a := congrArg (D^t * ·) part
  dsimp only at a
  rw [Nat.mul_add,Nat.mul_comm (D^t) (xs.length*d^t)] at a
  have b := congrArg (xs.length*d^t * ·) (complement gate t)
  dsimp only at b
  rw [Nat.mul_add] at b
  have lower : total xs (fun x => wins d (s x) (r x) t) ≤
      total xs (fun x => wins d (s x) (d-s x) t) := by
    apply monotone
    intro x
    have h := fit x
    exact monoRetry (by omega) t
  exact Nat.le_trans (Nat.mul_le_mul_left _ lower) (by omega)

#print axioms complement
#print axioms noRelease
#print axioms cap
end LatticePost.Completion.Guard
