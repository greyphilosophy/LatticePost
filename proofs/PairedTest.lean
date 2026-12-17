import OrdinaryComparison

/-! A fair coin combines the two MLWE tests. Use the complement on
    the second branch, so opposite changes in the two acceptance
    probabilities reinforce each other. Only one execution is needed. -/
namespace LatticePost.Ordinary
open Classical PointMass ClassicalGame Transform Bounds Forgery
noncomputable section
set_option exponentiation.threshold 42000

variable {q s : Nat}

private theorem testBound (g : Case q s) (a : Matrix) (p : Public) :
    test g a p ≤ lifts * (tableCount * tapes (512*s)) := by
  unfold test
  have small (x : Nat) (xs : List Fork.Coins) (f : Fork.Coins → Nat)
      (sz : xs.length = x) (h : ∀ cs, f cs ≤ 1) : total xs f ≤ x := by
    simpa only [sz,Nat.mul_one] using boundSum xs f 1 h
  have count : coins.xs.length = lifts := coins.size
  conv => rhs; rw [← count,← tables.size]
  apply boundSum
  intro v
  apply boundSum
  intro base
  apply small _ _ _ (Fork.rollSize _ _ _)
  intro cs
  unfold bit
  split <;> decide

private theorem keyBound (gs : List (Case q s)) : ordinary gs ≤ denominator gs := by
  let n := tableCount * tapes (512*s)
  let sk := tuples 2816 9
  have each (g : Case q s) :
      keyOnly g ≤ sk.xs.length * (setups.xs.length * (lifts * n)) :=
    boundSum sk.xs _ _ (fun _ => boundSum setups.xs _ _ (fun _ => testBound _ _ _))
  apply Nat.le_trans (Nat.mul_le_mul_right _ (boundSum gs _ _ each))
  unfold n sk denominator trials games population
  rw [List.length_map,(tuples 2816 9).size]
  have order (x w a l n r : Nat) : x*(w*(a*(l*n)))*r = x*(w*(a*n))*r*l := by ac_rfl
  exact Nat.le_of_eq (order _ _ _ _ _ _)

private theorem randomBound (gs : List (Case q s)) :
    total gs uniform * 9^2816 ≤ denominator gs := by
  let n := tableCount * tapes (512*s)
  have each (g : Case q s) :
      uniform g ≤ setups.xs.length * (columns.xs.length * (lifts * n)) :=
    boundSum setups.xs _ _ (fun _ => boundSum columns.xs _ _ (fun _ => testBound _ _ _))
  apply Nat.le_trans (Nat.mul_le_mul_right _ (boundSum gs _ _ each))
  unfold n denominator trials games population
  rw [List.length_map,columns.size]
  have order (x w a l n r : Nat) : x*(a*(r*(l*n)))*w = x*(w*(a*n))*r*l := by ac_rfl
  exact Nat.le_of_eq (order _ _ _ _ _ _)

/-- Toss a fair coin. Either accept the full-column simulation's
    forgery or accept when the rounded-key experiment does not win.
    Counts include the coin, so normalize by twice denominator. -/
def structuredAccept (gs : List (Case q s)) :=
  total (games gs) structuredCount * 8380417^1536 * lifts + (denominator gs - ordinary gs)
def randomAccept (gs : List (Case q s)) :=
  total (games gs) uniformCount * 9^2816 * lifts + (denominator gs - total gs uniform * 9^2816)
def jointGap (gs : List (Case q s)) := gap (structuredAccept gs) (randomAccept gs)

/-- The uniform branch cancels down to exactly the digest collision
    contribution above a half. -/
theorem cancellation (gs : List (Case q s)) :
    randomAccept gs = denominator gs + digestCost gs := by
  have h := randomBound gs
  rw [mixedUniform,Nat.mul_right_comm] at h
  unfold randomAccept digestCost
  rw [mixedSplit,mixedUniform,Nat.mul_right_comm (total _ targetCount),
    Nat.add_mul,Nat.add_mul]
  omega

private theorem combine {x y n r l a b v c m k : Nat}
    (sim : gap x y * m ≤ n * k)
    (valid : a ≤ n*r*l) (cancel : b = n*r*l + c)
    (eq : v = gap (y*r*l + (n*r*l - a)) b) :
    x*r*l*m ≤ (a + v + c)*m + n*r*l*k := by
  have main : y*r*l ≤ a + v + c := by
    rw [eq,cancel]
    unfold gap
    omega
  have ex : x*r*l ≤ (a+v+c) + gap x y*r*l := by
    have aux : x ≤ y + gap x y := by unfold gap; omega
    have h := Nat.mul_le_mul_right l (Nat.mul_le_mul_right r aux)
    rw [Nat.add_mul,Nat.add_mul] at h
    exact Nat.le_trans h (Nat.add_le_add_right main _)
  apply Nat.le_trans (Nat.mul_le_mul_right m ex)
  rw [Nat.add_mul]
  apply Nat.add_le_add_left
  rw [Nat.mul_right_comm _ l m,Nat.mul_right_comm _ r m,
    Nat.mul_right_comm (n*r) l k,Nat.mul_right_comm n r k]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sim)

/-- The joint gap counts twice the distinguishing advantage when
    normalized by the common denominator. -/
theorem paired (gs : List (Case q s)) (pos : 0 < gs.length) :
    lp gs * 2^2303 ≤ (ordinary gs + jointGap gs + digestCost gs) * 2^2303 +
        denominator gs * charge (q+1) (512*s) := by
  have p : 0 < (games gs).length := by rw [games,List.length_map]; exact pos
  exact combine (r := 8380417^1536) (l := lifts) (v := jointGap gs)
    (numericalCorollary (simulation (games gs) p)) (keyBound gs) (cancellation gs) rfl

private theorem alternative {x y b c d k m : Nat} (pos : 0 < m)
    (base : x*m ≤ (y+b+c)*m+d*k)
    (small : k*16 ≤ m) (coll : c*16 ≤ d)
    (success : d ≤ 2*x) : d ≤ 4*y ∨ d ≤ 8*b := by
  have sim := Nat.mul_le_mul_left d small
  have f := Nat.mul_le_mul_right 16 base
  rw [Nat.add_mul,Nat.mul_right_comm _ m 16,Nat.mul_right_comm _ m 16,
    Nat.mul_assoc d k 16] at f
  have le : x*16 ≤ (y+b+c)*16 + d := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.add_mul]
    exact Nat.le_trans f (Nat.add_le_add_left sim _)
  omega

/-- If LP wins at least half the time and digest collisions have
    probability at most 1/16, then the ordinary reader wins at least
    1/4 of the time or the paired MLWE advantage is at least 1/16. -/
theorem half (gs : List (Case q s)) (pos : 0 < gs.length)
    (qh : q+1 ≤ 2^128) (qs : s ≤ 2^128)
    (coll : digestCost gs * 16 ≤ denominator gs)
    (success : denominator gs ≤ 2 * lp gs) :
    denominator gs ≤ 4 * ordinary gs ∨ denominator gs ≤ 8 * jointGap gs := by
  have t := Nat.mul_le_mul_left 512 qs
  have cap : charge (q+1) (512*s) * 16 ≤ 2^2303 :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul t
      (Nat.add_le_add (Nat.mul_le_mul_left 2 qh) t))) (by decide +kernel)
  exact alternative (by decide +kernel : 0 < 2^2303) (paired gs pos) cap coll success

#print axioms cancellation
#print axioms paired
#print axioms half

end
end LatticePost.Ordinary
