import Counts

/-!
For a common uniform target translated back to proposal space, average pair
overlap limits the mass that can be accepted. Counts share a denominator.
The application to c·s and the estimate by Hölder are in docs/rejection-limit.md.
-/
namespace LatticePost.OverlapLimit
open LatticePost.PointMass

private theorem doubleProduct (x y : Nat) : 2*x*y ≤ x*x + y*y := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm k x, Nat.two_mul]
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm k y, Nat.two_mul]
    omega

/-- At a proposal y, m is the number of translated boxes covering y.
    Each asks for a units of mass, and each can obtain at most q. -/
private theorem atPoint (m a q D K : Nat) :
    m * (2*D*K*a) ≤ (m*(a-q)) * (2*D*K) + m^2 * (D^2*a) + q * K^2 := by
  have small := Nat.mul_le_mul_right (min a q) (doubleProduct (m*D) K)
  rw [Nat.add_mul] at small
  have h := Nat.le_trans small (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.min_le_left a q))
    (Nat.mul_le_mul_left _ (Nat.min_le_right a q)))
  have e : m * (2*D*K*a) =
      m*(a-q)*(2*D*K) + 2*(m*D)*K*min a q := by
    calc
      _ = m*(2*D*K)*a := by ac_rfl
      _ = m*(2*D*K)*((a-q)+min a q) :=
        congrArg (m*(2*D*K)*·) (by omega)
      _ = _ := by rw [Nat.mul_add]; ac_rfl
  rw [e, Nat.add_assoc, Nat.pow_two, Nat.pow_two, Nat.pow_two]
  apply Nat.add_le_add_left
  exact Nat.le_trans h (by apply Nat.le_of_eq; ac_rfl)

/-- K equally likely shifts with M output points each. Each point has ideal
    mass a/N for N = total ys q. If the mean fractional overlap is ≤ 1/D,
    then the ideal pass rate aM/N is ≤ 1/D plus twice the mean deficit.
    Actual accepted mass at a point is bounded by the proposal mass q there.
    The deficit in this theorem is a lower bound on the total variation error
    summed over shifts and multiplied by N. -/
theorem uniformLimit {Y : Type} (ys : List Y) (m q : Y → Nat) (K M D a : Nat)
    (keys : 0 < K) (volume : total ys m = K*M)
    (overlap : total ys (fun y => (m y)^2) * D ≤ K^2 * M) :
    K*M*(D*a) ≤ (total ys q)*K + total ys (fun y => m y*(a-q y))*(2*D) := by
  have h := monotone ys (fun y => atPoint (m y) a (q y) D K)
  rw [plus, plus, ← scale, ← scale, ← scale, ← scale, volume] at h
  have cap : total ys (fun y => (m y)^2) * (D^2*a) ≤ K*M*(D*a)*K := by
    calc
      _ = total ys (fun y => (m y)^2) * D * (D*a) := by
        rw [Nat.pow_two]; ac_rfl
      _ ≤ K^2*M*(D*a) := Nat.mul_le_mul_right _ overlap
      _ = _ := by rw [Nat.pow_two]; ac_rfl
  have twice : K*M*(2*D*K*a) = K*M*(D*a)*K + K*M*(D*a)*K := by
    rw [← Nat.two_mul]; ac_rfl
  rw [twice, Nat.pow_two K, ← Nat.mul_assoc (total ys q) K K] at h
  apply Nat.le_of_mul_le_mul_right _ keys
  rw [Nat.add_mul, Nat.mul_assoc _ (2*D) K]
  omega

#print axioms uniformLimit
end LatticePost.OverlapLimit
