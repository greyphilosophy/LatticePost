import Adjustment

/-! Convert marginal counts to a joint lower bound. The residual
    low digits are independent of the column. Hint bits need not be
    independent of each other. -/
namespace LatticePost.Completion
open PointMass
open ClassicalGame (prodSum scaleL)
open scoped Lean.Grind
set_option maxHeartbeats 900000
variable {X : Type} {N n m l : Nat}

theorem uniformAt (j : Fin N) (f : Fin l → Nat) :
    l * total (tuples N l).xs (fun x => f (x j)) =
      (tuples N l).xs.length * total (digits l).xs f := by
  rw [fresh j]
  simp only [replace,if_true,constant]

theorem hintTotal (a : Space X n) (j : Fin N) (v : X → Int)
    (f : Int → Fin l → Nat) (count : ∀ z, total (digits l).xs (f z) ≤ z.natAbs)
    (mean : total a.xs (fun x => (v x).natAbs) ≤ a.xs.length * m) :
    l * total (product a (tuples N l)).xs (fun p => f (v p.1) (p.2 j)) ≤
      (product a (tuples N l)).xs.length * m := by
  let b := tuples N l
  rw [prodSum,scaleL]
  change total a.xs (fun x => l * total b.xs (fun y => f (v x) (y j))) ≤ _
  have bound (x : X) : l * total b.xs (fun y => f (v x) (y j)) ≤
      b.xs.length * (v x).natAbs :=
    Nat.le_trans (Nat.le_of_eq (uniformAt j (f (v x)))) (Nat.mul_le_mul_left _ (count _))
  refine Nat.le_trans (monotone a.xs bound) ?_
  rw [← scaleL]
  refine Nat.le_trans (Nat.mul_le_mul_left b.xs.length mean) ?_
  rw [a.size,b.size,(product _ _).size]
  exact Nat.le_of_eq (by ac_rfl)

theorem tailTotal {Y : Type} {k P : Nat} (a : Space X n) (b : Space Y k) (f : X → Nat)
    (bound : 10^11 * total a.xs f ≤ a.xs.length*P) :
    10^11 * total (product a b).xs (fun p => f p.1) ≤ (product a b).xs.length*P := by
  rw [prodSum]
  simp only [constant]
  rw [← scaleL,Nat.mul_left_comm]
  refine Nat.le_trans (Nat.mul_le_mul_left b.xs.length bound) ?_
  rw [a.size,b.size,(product _ _).size]
  exact Nat.le_of_eq (by ac_rfl)

def charge (γ h : Nat) (z : Int) (changed : Nat) :=
  bit (γ ≤ z.natAbs)*h + changed

theorem coordinateCost {γ M P : Nat} (a : Space X n) (j : Fin N) (v : X → Int)
    (f : Int → Fin l → Nat) (count : ∀ z, total (digits l).xs (f z) ≤ z.natAbs)
    (stats : estimates a.xs v γ M P) (h : Nat) :
    (l*10^11) * total (product a (tuples N l)).xs
        (fun p => charge γ h (v p.1) (f (v p.1) (p.2 j))) ≤
      (product a (tuples N l)).xs.length * (P*l*h+M*10^11) := by
  let xs := (product a (tuples N l)).xs
  have low := hintTotal a j v f count stats.1
  have high := tailTotal a (tuples N l) (fun x => bit (γ ≤ (v x).natAbs)) stats.2
  simp only [charge,plus,← scale]
  rw [Nat.mul_add,Nat.mul_add xs.length]
  apply Nat.add_le_add
  · exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul_right (l*h) high) (Nat.le_of_eq (by ac_rfl)))
  · exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul_right (10^11) low) (Nat.le_of_eq (by ac_rfl)))

theorem combineCosts (xs : List X) (cost : X → Fin N → Nat)
    (D R : Nat) (bounded : ∀ i, D * total xs (fun x => cost x i) ≤ xs.length * R) :
    D * total xs (fun x => total (digits N).xs (cost x)) ≤ xs.length * (N*R) := by
  rw [commute xs (digits N).xs cost,scaleL]
  apply Nat.le_trans (monotone _ bounded)
  rw [constant,(digits N).size]
  exact Nat.le_of_eq (by ac_rfl)

theorem costMargin {D R h pct ok n : Nat}
    (dh : 0 < D*h) (margin : 1000*R + pct*D*h ≤ 1000*D*h)
    (loss : n*(D*h) ≤ ok*(D*h) + n*R) : pct*n ≤ 1000*ok := by
  have cover := Nat.mul_le_mul_left n margin
  have upper := Nat.mul_le_mul_left 1000 loss
  apply Nat.le_of_mul_le_mul_left _ dh
  apply Nat.le_of_add_le_add_right (b := 1000*(n*R))
  calc
    _ = n*(1000*R + pct*D*h) := by rw [Nat.mul_add n,Nat.add_comm]; ac_rfl
    _ ≤ n*(1000*D*h) := cover
    _ = 1000*(n*(D*h)) := by ac_rfl
    _ ≤ 1000*(ok*(D*h) + n*R) := upper
    _ = _ := by rw [Nat.mul_add]; ac_rfl

theorem postBudget (xs : List X) (cost : X → Fin N → Nat)
    (good : X → Prop) [DecidablePred good] (h D R pct : Nat)
    (dh : 0 < D*h) (margin : 1000*(N*R) + pct*D*h ≤ 1000*D*h)
    (bounded : ∀ i, D * total xs (fun x => cost x i) ≤ xs.length*R)
    (sufficient : ∀ x, total (digits N).xs (cost x) < h → good x) :
    pct * xs.length ≤ 1000 * total xs (fun x => bit (good x)) := by
  apply costMargin dh margin
  have step : xs.length * h ≤ total xs (fun x => bit (good x))*h +
      total xs (fun x => total (digits N).xs (cost x)) := by
    rw [← constant,scale,← plus]
    apply monotone
    intro x
    by_cases ok : good x
    · simp [bit,ok]
    · simpa [bit,ok] using Nat.le_of_not_lt (fun low => ok (sufficient x low))
  have le := Nat.mul_le_mul_left D step
  rw [Nat.mul_add,Nat.mul_left_comm D xs.length,Nat.mul_left_comm D (total _ _)] at le
  exact Nat.le_trans le (Nat.add_le_add_left (combineCosts xs cost D R bounded) _)

theorem hintWeight (xs : List X) (p : X → Prop) [DecidablePred p] :
    xs.countP (fun i => decide (p i)) = total xs (fun i => bit (p i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.countP_cons,ih,total,Nat.add_comm]
    simp only [bit,decide_eq_true_eq]

theorem chargePass (hi : Int → Int) (γ h : Nat) (r v : Fin N → Int)
    (small : total (digits N).xs (fun i => charge γ h (v i)
      (bit (hi (r i + v i) ≠ hi (r i)))) < h) :
    (∀ i, -(γ : Int) < v i ∧ v i < γ) ∧
      (digits N).xs.countP (fun i => decide (hi (r i+v i) ≠ hi (r i))) < h := by
  constructor
  · intro i
    have le := termLe (digits N).xs
      (fun i => charge γ h (v i) (bit (hi (r i+v i) ≠ hi (r i)))) ((digits N).all i)
    have t := Nat.lt_of_le_of_lt le small
    simp only [charge,bit] at t
    split at t <;> omega
  · rw [hintWeight]
    apply Nat.lt_of_le_of_lt _ small
    apply monotone
    intro i
    exact Nat.le_add_left _ _

#print axioms coordinateCost
#print axioms postBudget
#print axioms chargePass
end LatticePost.Completion
