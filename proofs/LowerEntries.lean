import LowerCertificate

/-! Decimal entries for the ideal and finite experiment at each cap.
    Charging one lookup error even for the first call is conservative. -/
namespace LatticePost.Completion.Lower
open Guard (slot)
set_option exponentiation.threshold 4000
set_option maxHeartbeats 1400000

structure Decimal where
  digits : Nat
  places : Nat
  deriving Inhabited

structure Pair where
  ideal : Decimal
  finite : Decimal
  deriving Inhabited

structure Row where
  tag : Nat
  size : Nat
  one : Pair
  middle : Pair
  last : Pair
  deriving Inhabited

def select (r : Row) (j : Fin 3) : Pair :=
  if j.val = 0 then r.one else if j.val = 1 then r.middle else r.last

def fits (l p E fee T B : Nat) (x : Decimal) :=
  decide (0 < x.digits ∧ 0 < T ∧
    (x.digits*B)*(1000*E*2^1024) + (T*10^x.places)*(1000*fee*2^1024) ≤
      (T*10^x.places)*(E*p*l))

def valid (D G p E b d : Nat) (r : Row) (j : Fin 3) :=
  let n := 2^slot j
  let l := lower (2^1024) D G (slot j)
  let pair := select r j
  fits l p E (n*n) 1 1 pair.ideal &&
    fits l p E (n*n) ((b-1)*(d-n)) (b*d) pair.finite

def certified (value population : Nat) (x : Decimal) : Prop :=
  0 < x.digits ∧ population*x.digits ≤ 10^x.places*value

variable {D G p E X R T B P F n : Nat}

theorem readBound (x : Decimal) (den : 0 < D) (gate : G ≤ D) (ep : 0 < E)
    (keep : X*T ≤ R*B)
    (law : R*(E*(p*wins D G (D-G) (2^n)*P)) ≤
      (1000*D^(2^n)*E)*F + R*(1000*D^(2^n)*(2^n*2^n*P)))
    (ok : fits (lower (2^1024) D G n) p E (2^n*2^n) T B x = true) :
    certified F (X*P) x := by
  have pos : 0 < (2^1024 : Nat) := by decide +kernel
  simp only [fits,decide_eq_true_eq] at ok
  exact ⟨ok.1,price (Nat.pow_pos den) ep ok.2.1 keep
    (exactPrice pos (grid pos den gate n) ok.2.2) law⟩

variable {b d : Nat}

theorem ideal (r : Row) (j : Fin 3) (den : 0 < D) (gate : G ≤ D) (ep : 0 < E)
    (law : E*(p*wins D G (D-G) (2^slot j)*P) ≤
      1000*D^(2^slot j)*(E*F + 2^slot j*2^slot j*P))
    (ok : valid D G p E b d r j = true) :
    certified F P (select r j).ideal := by
  rw [Nat.mul_add,← Nat.mul_assoc _ E] at law
  simp only [valid,Bool.and_eq_true] at ok
  have h := readBound (P := P) (F := F) (X := 1) (R := 1)
    (select r j).ideal den gate ep (Nat.le_refl _) (by simpa only [Nat.one_mul] using law) ok.1
  simpa only [Nat.one_mul] using h

theorem finite {C : Nat} (r : Row) (j : Fin 3)
    (den : 0 < D) (gate : G ≤ D) (ep : 0 < E)
    (keep : X*((b-1)*(d-2^slot j)) ≤ R*(b*d))
    (law : R*(E*(p*wins D G (D-G) (2^slot j)*P)) ≤
      (1000*D^(2^slot j)*E*C)*F + R*(1000*D^(2^slot j)*(2^slot j*2^slot j*P)))
    (ok : valid D G p E b d r j = true) :
    certified (C*F) (X*P) (select r j).finite := by
  rw [Nat.mul_assoc (1000*D^(2^slot j)*E)] at law
  simp only [valid,Bool.and_eq_true] at ok
  exact readBound _ den gate ep keep law ok.2

theorem unscale {C U : Nat} (x : Decimal) (pos : 0 < P) (eq : P = U*C)
    (h : certified (C*F) (X*P) x) : certified F (X*U) x := by
  rw [eq] at pos h
  refine ⟨h.1,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_mul_pos_left pos)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h.2 (Nat.le_of_eq (by ac_rfl)))

#print axioms ideal
#print axioms finite
#print axioms unscale
end LatticePost.Completion.Lower
