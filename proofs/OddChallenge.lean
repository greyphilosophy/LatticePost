import QuantumTarget

/-! Multiplication by an odd list of signed shifts is injective over
    integer vectors. Work modulo two first, then divide by two. -/
namespace LatticePost.ColumnInformation
open Classical PointMass ClassicalGame Transform Bounds
noncomputable section

private theorem rollAdd (x : Signed) (m n : Nat) :
    roll (roll x m) n = roll x (m+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [roll,ih,← Nat.add_assoc,roll]

private theorem rollLin (x y : Signed) (a b : Int) (n : Nat) (i : Index) :
    roll (fun j => a*x j + b*y j) n i = a*roll x n i + b*roll y n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [roll,turn,Fin.cases_zero,ih]; grind
    | succ j => exact ih j.castSucc

theorem actionLin (x y : Signed) (a b : Int) (c : List Term) (i : Index) :
    action (fun j => a*x j + b*y j) c i = a*action x c i + b*action y c i := by
  induction c with
  | nil => simp [action]
  | cons z c ih =>
    simp only [action,ih,rollLin]
    split <;> grind

private theorem commuteTurn (x : Signed) (c : List Term) (i : Index) :
    action (turn x) c i = turn (action x c) i := by
  have shift (j : Nat) : roll (turn x) j = turn (roll x j) := by
    change roll (roll x 1) j = _
    rw [rollAdd,Nat.add_comm,roll]
  induction c with
  | nil => cases i using Fin.cases <;> simp [turn,action]
  | cons z c ih =>
    simp only [action,shift,ih]
    cases i using Fin.cases <;> simp only [turn,Fin.cases_zero,Fin.cases_succ]
    all_goals split <;> omega

private theorem zeroShift (x : Signed) (c : Challenge)
    (zero : ∀ i, action x c.val i = 0) (n : Nat) (i : Index) :
    action (roll x n) c.val i = 0 := by
  induction n generalizing i with
  | zero => exact zero i
  | succ n ih =>
    rw [roll,commuteTurn]
    cases i using Fin.cases <;> simp [turn,ih]

private def cyclic (x : Signed) (d : Nat) := ∀ n i, roll x (n+d) i % 2 = roll x n i % 2

private theorem periodic (x : Signed) : cyclic x 256 := by
  have coord (n : Nat) (i : Index) :
      roll x n i % 2 = x ⟨(i.val + 256 - n%256)%256,by omega⟩ % 2 := by
    induction n generalizing i with
    | zero => simp [roll,Nat.mod_eq_of_lt i.isLt]
    | succ n ih =>
      cases i using Fin.cases with
      | zero =>
        have e := ih (Fin.last 255)
        change (-roll x n (Fin.last 255)) % 2 = _
        simp only [Fin.val_last,Fin.val_zero] at e ⊢
        have eq : (255+256-n%256)%256 = (0+256-(n+1)%256)%256 := by omega
        simp only [eq] at e
        omega
      | succ j =>
        have e := ih j.castSucc
        change roll x n j.castSucc % 2 = _
        simp only [Fin.coe_castSucc,Fin.val_succ] at e ⊢
        have eq : (j.val+256-n%256)%256 = (j.val+1+256-(n+1)%256)%256 := by omega
        simpa only [eq] using e
  intro n i
  rw [coord,coord]
  simp

private theorem parity (c : Challenge) (k : Nat) (x : Signed)
    (zero : ∀ i, action x c.val i = 0) (per : cyclic x (2^k)) :
    ∀ i, x i % 2 = 0 := by
  induction k generalizing x with
  | zero =>
    intro i
    have flat (n : Nat) : roll x n i % 2 = x i % 2 := by
      induction n with
      | zero => rfl
      | succ n ih => exact (per n i).trans ih
    have mass (ts : List Term) : action x ts i % 2 = (ts.length * x i : Int) % 2 := by
      induction ts with
      | nil => simp [action]
      | cons z ts ih =>
        have := flat z.1.val
        simp only [action,List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
        split <;> omega
    have e := mass c.val
    rw [zero,c.property] at e
    omega
  | succ k ih =>
    let d := 2^k
    let y : Signed := fun i => 1*x i + 1*roll x d i
    have zy : ∀ i, action y c.val i = 0 := by
      intro i; unfold y; rw [actionLin,zero,zeroShift x c zero]; rfl
    have py : cyclic y d := by
      intro n i
      have e := per n i
      rw [Nat.pow_succ,show n+2^k*2 = d+(n+d) by unfold d; omega] at e
      unfold y
      rw [rollLin,rollLin,rollAdd,rollAdd x d n,Nat.add_comm d n]
      omega
    have even := ih y zy py
    apply ih x zero
    intro n i
    have step : ∀ j, roll x d j % 2 = x j % 2 := by
      intro j; have z := even j; unfold y at z; omega
    rw [Nat.add_comm,← rollAdd]
    induction n generalizing i with
    | zero => exact step i
    | succ n ind =>
      cases i using Fin.cases with
      | zero =>
        simp only [roll,turn,Fin.cases_zero]
        have := ind (Fin.last 255)
        omega
      | succ j => exact ind j.castSucc

theorem integral (c : Challenge) (k : Nat) (x : Signed)
    (zero : ∀ i, action x c.val i = 0) (small : ∀ i, - (k:Int) ≤ x i ∧ x i ≤ k) :
    ∀ i, x i = 0 := by
  induction k generalizing x with
  | zero => intro i; have := small i; omega
  | succ k ih =>
    have even := parity c 8 x zero (periodic x)
    let y : Signed := fun i => x i / 2
    have eq : (fun j => 2*y j + 0*y j) = x := by
      funext i; have := even i; unfold y; omega
    have zy (i : Index) : action y c.val i = 0 := by
      have h := actionLin y y 2 0 c.val i
      rw [eq,zero] at h
      omega
    have sy (i : Index) : -(k:Int) ≤ y i ∧ y i ≤ k := by
      have := small i; have := even i; unfold y; omega
    intro i
    have h := ih y zy sy i
    have := even i
    unfold y at h
    omega

#print axioms actionLin
#print axioms integral
end
end LatticePost.ColumnInformation
