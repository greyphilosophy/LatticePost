import GuardGrid

/-! Connect displayed decimal and power-of-two bounds to exact counts. -/
namespace LatticePost.Completion.Guard

set_option exponentiation.threshold 2048

structure Entry where
  digits : Nat
  places : Nat
  exponent : Nat
  deriving Inhabited

structure Row where
  tag : Nat
  size : Nat
  one : Entry
  middle : Entry
  last : Entry
  deriving Inhabited

def slot (j : Fin 3) : Nat := if j.val = 0 then 0 else if j.val = 1 then 9 else 17

def select (r : Row) (j : Fin 3) : Entry :=
  if j.val = 0 then r.one else if j.val = 1 then r.middle else r.last

def valid (D G : Nat) (r : Row) (j : Fin 3) :=
  let c := ceiling (2^1024) D G (slot j)
  let e := select r j
  decide (c * 10^e.places ≤ 2^1024 * e.digits ∧ c * 2^e.exponent ≤ 2^1024)

def certified (value population : Nat) (e : Entry) : Prop :=
  value * 10^e.places ≤ population * e.digits ∧ value * 2^e.exponent ≤ population

private theorem price {a v p c d b : Nat} (pos : 0 < a)
    (h : a*v ≤ p*c) (cap : c*d ≤ a*b) : v*d ≤ p*b := by
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_right _ h) ?_
  rw [Nat.mul_assoc p]
  exact Nat.le_trans (Nat.mul_le_mul_left p cap) (Nat.le_of_eq (by ac_rfl))

theorem readBound {D G value population : Nat} (r : Row) (j : Fin 3)
    (den : 0 < D) (gate : G ≤ D)
    (theory : D^(2^slot j)*value ≤ population*wins D G (D-G) (2^slot j))
    (ok : valid D G r j = true) :
    certified value population (select r j) := by
  have pos : 0 < (2^1024 : Nat) := by decide +kernel
  have h := certificate pos den gate theory (Nat.le_refl _)
  simp only [valid,decide_eq_true_eq] at ok
  exact ⟨price pos h ok.1,by simpa only [Nat.mul_one] using
    (price (b := 1) pos h (by rw [Nat.mul_one]; exact ok.2))⟩

#print axioms readBound
end LatticePost.Completion.Guard
