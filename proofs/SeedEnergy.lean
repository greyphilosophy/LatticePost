import QuantumCertificate

/-! Quadratic accounting for a hidden lookup. The counters include zero,
    where the corresponding differences must vanish. -/
namespace LatticePost.Seeded
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
noncomputable section
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

theorem nonnegInv (j : Nat) : 0 ≤ (Nat.cast j : R)⁻¹ :=
  @Fractions.pos R _ _ (by infer_instance) fieldFractions j

theorem cancelInv (j : Nat) (hj : 0 < j) : (Nat.cast j : R)⁻¹ * Nat.cast j = 1 :=
  Field.inv_mul_cancel (castNotZero _ hj)

def cost (j : Nat) (x : R) := (Nat.cast j : R)⁻¹ * (x*x)

omit [LinearOrder R] [OrderedRing R] in
theorem costZero (j : Nat) : cost j (0:R) = 0 := by unfold cost; grind

theorem costPos (j : Nat) (x : R) : 0 ≤ cost j x := by
  have h : 0 ≤ x^2 := OrderedRing.sq_nonneg
  exact OrderedRing.mul_nonneg (nonnegInv (R := R) j) (by grind)

theorem dual (j : Nat) (x s : R) (ok : j = 0 → x = 0) :
    2*s*x ≤ cost j x + Nat.cast j * (s*s) := by
  by_cases e : j = 0
  · rw [ok e,costZero,e,Semiring.natCast_zero]; grind
  have h := OrderedRing.mul_nonneg (nonnegInv (R := R) j)
    (show 0 ≤ (x - Nat.cast j * s)^2 from OrderedRing.sq_nonneg)
  have eq (a b : R) (inv : a*b = 1) :
      a*(x-b*s)^2 = a*(x*x) - 2*s*x + b*(s*s) := by
    have : a*(x-b*s)^2 = a*(x*x) + (a*b)*(-2*s*x + b*(s*s)) := by grind
    rw [this,inv]; grind
  rw [eq _ _ (cancelInv (R := R) j (by omega))] at h
  unfold cost
  grind

theorem attained {j : Nat} (hj : 0 < j) (x : R) :
    ∃ s : R, cost j x + Nat.cast j * (s*s) = 2*s*x := by
  refine ⟨(Nat.cast j : R)⁻¹*x,?_⟩
  have aux (a b : R) (inv : a*b = 1) : b*((a*x)*(a*x)) = a*(x*x) := by
    have : b*((a*x)*(a*x)) = a*b*(a*(x*x)) := by grind
    rw [this,inv]; grind
  rw [aux _ _ (cancelInv (R := R) j hj),cost]; grind

theorem addCost (j k : Nat) (x y : R) (ok : j = 0 → x = 0) (hk : 0 < k) :
    cost (j+k) (x+y) ≤ cost j x + cost k y := by
  obtain ⟨s,h⟩ := attained (show 0 < j+k by omega) (x+y)
  rw [Semiring.natCast_add] at h
  have a := dual j x s ok
  have d := dual k y s (by omega)
  grind

theorem byOne (j : Nat) (x y : R) (ok : j = 0 → x = y) :
    2 * cost (2*j+1) x ≤ cost j (y-x) + 2*(y*y) := by
  obtain ⟨s,h⟩ := attained (show 0 < 2*j+1 by omega) x
  rw [Semiring.natCast_succ,Semiring.natCast_mul,← Semiring.ofNat_eq_natCast 2] at h
  have a := dual j (y-x) (-2*s) (by intro e; rw [ok e]; grind)
  have d : 0 ≤ (y-s)^2 := OrderedRing.sq_nonneg
  grind

def weight (b : Space I n) (j : Nat) (u : I → R) := (Nat.cast j : R)⁻¹ * energy (coords b) u

theorem weightSum (b : Space I n) (j : Nat) (u : I → R) :
    weight b j u = sum b.xs (fun i => cost j (u i)) := by
  simp only [weight,cost,energy,coords,scalar]

theorem weightPos (b : Space I n) (j : Nat) (u : I → R) :
    0 ≤ weight b j u := OrderedRing.mul_nonneg (nonnegInv (R := R) j) (positiveEnergy b u)

theorem weightZero (b : Space I n) (j : Nat) :
    weight b j (fun _ => (0:R)) = 0 := by rw [weightSum]; simp only [costZero,sumZero]

theorem addWeight (b : Space I n) (j k : Nat) (u v : I → R)
    (ok : j = 0 → ∀ i, u i = 0) (hk : 0 < k) :
    weight b (j+k) (fun i => u i + v i) ≤ weight b j u + weight b k v := by
  rw [weightSum,weightSum,weightSum,← sumAdd]
  exact sumLe _ (fun i => addCost _ _ _ _ (fun z => ok z i) hk)

theorem diffWeight (b : Space I n) (j : Nat) (u v : I → R) :
    weight b (j+j) (fun i => u i - v i) ≤ weight b j u + weight b j v := by
  rw [weightSum,weightSum,weightSum,← sumAdd]
  apply sumLe
  intro i
  by_cases h : j = 0
  · subst j
    simp only [cost,Nat.zero_add,Semiring.natCast_zero,Field.inv_zero]
    grind
  have a := addCost j j (u i) (-(v i)) (by intro z; contradiction) (by omega)
  rw [AddCommGroup.sub_eq_add_neg]
  unfold cost at *
  grind

#print axioms dual
#print axioms addWeight
#print axioms diffWeight
end
end LatticePost.Seeded
