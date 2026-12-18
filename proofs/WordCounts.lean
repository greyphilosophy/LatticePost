import YieldNumbers

/-! Count a bounded sum by telescoping one free digit at a time.
    The integer inclusion-exclusion formula evaluated by YieldNumbers is
    identified with an iterated sum over all 8192^tau choices. -/
namespace LatticePost.Completion
open Fork.Ideal (choose fastEq)
open scoped Lean.Grind
set_option maxHeartbeats 800000

def sumN (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumN f n + f n

def cubeN (b : Nat) : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | t+1, f => cubeN b t (fun s => sumN (fun i => f (s+i)) b)

abbrev cube := cubeN 8192

theorem sumSub (f g : Nat → Int) (n : Nat) :
    sumN (fun i => f i - g i) n = sumN f n - sumN g n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,sumN,sumN,ih]; omega

theorem cubeSub {b : Nat} (t : Nat) (f g : Nat → Int) :
    cubeN b t (fun s => f s - g s) = cubeN b t f - cubeN b t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    rw [cubeN,cubeN,cubeN]
    simp only [sumSub]
    exact ih _ _

/-- The unbounded cumulative count, extended by zero for negative caps. -/
def cup (d : Nat) (x : Int) : Int :=
  if 0 ≤ x then choose (x.toNat+d) d else 0

theorem chooseOver (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rw [choose]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose,ih _ (by omega),ih _ (by omega)]

theorem chooseEq (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose,chooseOver _ _ (by omega),ih]

theorem cupStep (d : Nat) (x : Int) :
    cup d x = cup (d+1) x - cup (d+1) (x-1) := by
  by_cases neg : x < 0
  · simp only [cup,if_neg (show ¬0 ≤ x by omega),if_neg (show ¬0 ≤ x-1 by omega),Int.sub_zero]
  by_cases zero : x = 0
  · subst x
    simp [cup,chooseEq]
  have pos : 0 ≤ x-1 := by omega
  have eq : (x-1).toNat+(d+1) = x.toNat+d := by omega
  simp only [cup,if_pos (Int.not_lt.mp neg),if_pos pos]
  rw [eq,show x.toNat+(d+1) = x.toNat+d+1 by omega,choose,Int.natCast_add]
  omega

theorem telescope (d n : Nat) (x : Int) :
    sumN (fun i => cup d (x-i)) n = cup (d+1) x - cup (d+1) (x-n) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [sumN,ih,cupStep d,show x-↑(n+1) = x-n-1 by omega]
    omega

def alt (t d : Nat) (x : Int) : Nat → Int
  | 0 => cup d x
  | j+1 => alt t d x j + (-1 : Int)^(j+1) * choose t (j+1) * cup d (x-8192*(j+1))

theorem altStep (t d : Nat) (x : Int) (j : Nat) :
    alt (t+1) d x (j+1) = alt t d x (j+1) - alt t d (x-8192) j := by
  induction j with
  | zero =>
    simp only [alt,choose,Int.natCast_add,Int.natCast_one,Int.natCast_zero,
      Int.zero_add,Int.mul_one]
    grind -cutsat
  | succ j ih =>
    rw [alt,ih,alt.eq_2 t d x (j+1),alt.eq_2 t d (x-8192) j,
      choose.eq_3 t (j+1),Int.natCast_add,Int.pow_succ]
    have e : x-8192-8192*((j : Int)+1) = x-8192*(↑(j+1)+1) := by omega
    rw [e]
    grind -cutsat

theorem altLast (t d : Nat) (x : Int) :
    alt t d x (t+1) = alt t d x t := by
  rw [alt,chooseOver _ _ (by omega)]
  simp

theorem countCup (t j : Nat) (x : Int) :
    cube t (fun s => cup j (x-s)) = alt t (t+j) x t := by
  unfold cube
  induction t generalizing j x with
  | zero => simp [cubeN,alt]
  | succ t ih =>
    rw [cubeN]
    have e (s : Nat) : sumN (fun i : Nat => cup j (x-↑(s+i))) 8192 =
        cup (j+1) (x-s) - cup (j+1) (x-8192-s) := by
      simp only [Int.natCast_add,← Int.sub_sub]
      rw [telescope,show (x-s-↑(8192 : Nat)) = x-8192-s by omega]
    simp only [e]
    rw [cubeSub,ih,ih,altStep,altLast,show t+1+j=t+(j+1) by omega]

theorem altStable (t d cap m n : Nat) (le : m ≤ n) (gate : t ≤ m ∨ cap/8192 ≤ m) :
    alt t d cap n = alt t d cap m := by
  induction n with
  | zero => rw [show m = 0 by omega]
  | succ n ih =>
    by_cases hs : m = n+1
    · rw [hs]
    rw [alt,ih (by omega)]
    rcases gate with smaller|smaller
    · rw [chooseOver _ _ (by omega)]
      simp
    · have neg : ¬0 ≤ (cap : Int)-8192*(n+1) := by omega
      simp only [cup,if_neg neg,Int.mul_zero,Int.add_zero]

theorem parity (n : Nat) : (-1 : Int)^n = if n%2 = 0 then 1 else -1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ,ih]
    split <;> split <;> first | omega | decide

theorem altEq (t d cap n : Nat) (le : n ≤ cap/8192) :
    alt t d cap n = alternating t d cap n := by
  induction n with
  | zero =>
    rw [alt,alternating,binomial,fastEq,cup,if_pos (by omega),Int.toNat_natCast]
  | succ n ih =>
    have pos : 0 ≤ (cap : Int)-8192*(n+1) := by omega
    have eq : ((cap : Int)-8192*(n+1)).toNat = cap - 8192*(n+1) := by omega
    rw [alt,ih (by omega),alternating,cup,if_pos pos,eq,Int.pow_succ,parity]
    simp only [binomial,fastEq]
    split <;> simp only [Int.one_mul,Int.neg_mul,Int.neg_neg]

theorem boxesEq (t j cap : Nat) :
    boxes t (t+j) cap = cube t (fun s => cup j ((cap : Int)-s)) := by
  rw [countCup,boxes,← altEq _ _ _ _ (Nat.le_refl _)]
  rcases Nat.le_total t (cap/8192) with h|h
  · exact altStable _ _ _ _ _ h (Or.inl (Nat.le_refl _))
  · exact (altStable _ _ _ _ _ h (Or.inr (Nat.le_refl _))).symm

theorem chooseOne (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose,choose,ih]

theorem cdf (t cap : Nat) :
    boxes t t cap = cube t (fun s => if s ≤ cap then 1 else 0) := by
  rw [show boxes t t cap = _ from boxesEq t 0 cap]
  apply congrArg (cube t)
  funext s
  rw [cup,choose]
  split <;> split <;> first | omega | rfl

theorem slack (t cap : Nat) :
    boxes t (t+1) cap = cube t (fun s => (↑(cap+1-s) : Int)) := by
  rw [boxesEq]
  apply congrArg (cube t)
  funext s
  rw [cup,chooseOne]
  split <;> omega

#print axioms countCup
#print axioms boxesEq
#print axioms cdf
#print axioms slack
end LatticePost.Completion
