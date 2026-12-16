import Std

/-! Arithmetic for the 256 evaluation points of FIPS 204 §2.5.
All finite checks reduce inside the kernel. -/
namespace LatticePost.Transform
open scoped Lean.Grind
abbrev F := Fin 8380417
abbrev Index := Fin 256

/-- Balanced recursion avoids a long kernel reduction stack. -/
private def check (p : Nat → Bool) : Nat → Nat → Bool
  | 0, i => p i
  | n+1, i => check p n i && check p n (i + 2^n)

private theorem checked {p : Nat → Bool} (n i : Nat) (h : check p n i = true)
    (j : Nat) (lo : i ≤ j) (hi : j < i + 2^n) : p j = true := by
  induction n generalizing i with
  | zero =>
    rw [Nat.pow_zero] at hi
    have e : i = j := by omega
    exact e ▸ h
  | succ n ih =>
    rw [check, Bool.and_eq_true] at h
    rw [Nat.pow_succ] at hi
    by_cases he : j < i + 2^n
    · exact ih i h.1 lo he
    · exact ih _ h.2 (by omega) (by omega)

private theorem trial : check (fun i => decide (8380417 % i ≠ 0)) 12 2 = true := by
  decide +kernel

theorem primeFactors (d : Nat) (hd : d ∣ 8380417) : d = 1 ∨ d = 8380417 := by
  have small (k : Nat) (hk : k ∣ 8380417) (h : k < 4098) : k = 1 := by
    have nz : k ≠ 0 := by rintro rfl; simp at hk
    by_cases e : k = 1
    · exact e
    have test := checked 12 2 trial k (by omega) h
    exact False.elim (of_decide_eq_true test (Nat.mod_eq_zero_of_dvd hk))
  by_cases sz : d < 4098
  · exact Or.inl (small d hd sz)
  obtain ⟨k,hk⟩ := hd
  have ks : k < 4098 := by
    apply Classical.byContradiction
    intro hn
    have := Nat.mul_le_mul (Nat.le_of_not_lt sz) (Nat.le_of_not_lt hn)
    omega
  have e := small k (by rw [hk]; exact Nat.dvd_mul_left _ _) ks
  rw [e, Nat.mul_one] at hk
  exact Or.inr hk.symm

theorem noZero {a b : F} (ha : a ≠ 0) (h : a*b = 0) : b = 0 := by
  have p : 8380417 ∣ a.val * b.val := Nat.dvd_of_mod_eq_zero (congrArg Fin.val h)
  have g : a.val.gcd 8380417 = 1 := by
    rcases primeFactors _ (Nat.gcd_dvd_right a.val _) with eq|eq
    · exact eq
    · have e := Nat.gcd_dvd_left a.val 8380417
      rw [eq] at e
      exact False.elim (ha (Fin.ext (Nat.eq_zero_of_dvd_of_lt e a.isLt)))
  have d := Nat.dvd_gcd p (Nat.dvd_mul_right 8380417 b.val)
  rw [Nat.gcd_mul_right, g, Nat.one_mul] at d
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt d b.isLt)

theorem cancel {a b c : F} (ha : a ≠ 0) (h : a*b = a*c) : b = c := by
  have hz : a * (b-c) = 0 := by grind
  have := noZero ha hz
  grind

private def rev : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => i%2 * 2^n + rev n (i/2)

private theorem revCheck :
    check (fun i => decide (rev 8 i < 256 ∧ rev 8 (rev 8 i) = i)) 8 0 = true := by
  decide +kernel

private theorem rev_ok (i : Index) :
    rev 8 i.val < 256 ∧ rev 8 (rev 8 i.val) = i.val :=
  of_decide_eq_true (checked 8 0 revCheck _ (Nat.zero_le _) i.isLt)

def root (i : Index) : F := (1753 : F) ^ (2 * rev 8 i.val + 1)

private theorem periodCheck :
    check (fun i => decide (i = 0 ∨ (1753 : F) ^ (2*i) ≠ 1)) 8 0 = true := by
  decide +kernel

private theorem powSucc (x : F) (n : Nat) : x^(n+1) = x^n*x := rfl

private theorem powAdd (x : F) (a b : Nat) : x ^ (a+b) = x^a * x^b := by
  induction b with
  | zero => change x^a = x^a * 1; grind
  | succ b ih =>
    rw [← Nat.add_assoc, powSucc, powSucc x b, ih]
    grind

private theorem powMul (x : F) (a b : Nat) : x ^ (a*b) = (x^a)^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, powAdd, ih, powSucc]

private theorem powNZ (n : Nat) : (1753 : F)^n ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [powSucc]
    intro h
    exact (by decide : (1753 : F) ≠ 0) (noZero ih h)

private theorem ordered {a b : Nat} (hab : a < b) (hb : b < 256) :
    (1753 : F) ^ (2*a+1) ≠ (1753 : F) ^ (2*b+1) := by
  intro h
  have e : (1753 : F)^(2*a+1) * (1753 : F)^(2*(b-a)) = (1753 : F)^(2*a+1) * 1 := by
    rw [← powAdd, show 2*a+1+2*(b-a) = 2*b+1 by omega, ← h]
    grind
  have period := cancel (powNZ _) e
  have test := of_decide_eq_true (checked 8 0 periodCheck (b-a) (by omega) (by
    change b-a < 256; omega))
  exact (test.resolve_left (by omega)) period

theorem distinct {i j : Index} (h : root i = root j) : i = j := by
  have hi := rev_ok i
  have hj := rev_ok j
  have he : rev 8 i.val = rev 8 j.val := by
    rcases Nat.lt_trichotomy (rev 8 i.val) (rev 8 j.val) with lt|eq|gt
    · exact False.elim (ordered lt hj.1 h)
    · exact eq
    · exact False.elim (ordered gt hi.1 h.symm)
  exact Fin.ext (hi.2.symm.trans ((congrArg (rev 8) he).trans hj.2))

theorem rootPower (i : Index) : root i ^ 256 = -1 := by
  have e : (1753 : F)^256 = -1 := by decide +kernel
  have sq : (-1 : F)^2 = 1 := by decide
  have ones (n : Nat) : (1 : F)^n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [powSucc, ih]; rfl
  unfold root
  rw [← powMul, Nat.mul_comm _ 256, powMul, e, powSucc, powMul, sq, ones]
  rfl

#print axioms primeFactors
#print axioms distinct
#print axioms rootPower
end LatticePost.Transform
