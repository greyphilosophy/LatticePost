import Hardness.Claim

/-! Exact cost of one particular proof format. Each list item names only
    one triple. This condition is absent in general Lean proof terms. -/
namespace LatticePost.Fixed.Explicit
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option exponentiation.threshold 400
def total (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total g n + g n

theorem addTotal (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

theorem totalBound (f : Nat → Nat) (n m : Nat) (h : ∀ i, i < n → f i ≤ m) :
    total f n ≤ n * m := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i e => h i (by omega))) (h n (by omega))

def mark (x i : Nat) := if x = i then 1 else 0
def hits : List Nat → Nat → Nat
  | [], _ => 0
  | x::xs, i => mark x i + hits xs i

theorem oneMark (x n : Nat) : total (mark x) n = if x < n then 1 else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,mark]; split <;> split <;> split <;> omega

theorem manyMarks (xs : List Nat) (n : Nat) : total (hits xs) n ≤ xs.length := by
  induction xs with
  | nil =>
    exact Nat.le_trans (totalBound (hits []) n 0 (fun _ _ => Nat.le_refl 0)) (by simp)
  | cons x xs ih =>
    change total (fun i => mark x i + hits xs i) n ≤ xs.length + 1
    rw [addTotal,oneMark]; split <;> omega

theorem hitPositive {i : Nat} {xs : List Nat} (h : i ∈ xs) : 1 ≤ hits xs i := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [hits]
    rcases List.mem_cons.mp h with rfl | h
    · simp [mark]
    · have := ih h; omega

theorem coverLength {xs : List Nat} {n : Nat} (h : ∀ i < n, i ∈ xs) :
    n ≤ xs.length := by
  apply Nat.le_trans _ (manyMarks xs n)
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [total]
    exact Nat.add_le_add (ih fun i le => h i (by omega))
      (hitPositive (h n (by omega)))

abbrev Cell := Nat × Nat × Nat
def index (v : Cell) := (v.1 - 2^126) + 2^126 * (v.2.1 + 2^104 * v.2.2)
def cell (i : Nat) : Cell :=
  (2^126 + i % 2^126, (i / 2^126) % 2^104, (i / 2^126) / 2^104)

theorem distinct (i : Nat) : index (cell i) = i := by
  change ((2^126 + i % 2^126) - 2^126) +
    2^126 * ((i / 2^126) % 2^104 + 2^104 * ((i / 2^126) / 2^104)) = i
  rw [Nat.add_sub_cancel_left,Nat.mod_add_div,Nat.mod_add_div]

theorem affordable (p : Program) (valid : syntaxOK p) (small : Paid.size p ≤ 2^126)
    (i : Nat) (hi : i < 2^330) :
    fits p (cell i).1 (cell i).2.1 (cell i).2.2 := by
  refine ⟨valid,Nat.le_trans small (Nat.le_add_right _ _),?_⟩
  have a := Nat.mod_lt i (show 0 < 2^126 by decide +kernel)
  have b := Nat.mod_lt (i / 2^126) (show 0 < 2^104 by decide +kernel)
  have c : i / 2^126 / 2^104 < 2^100 := by
    rw [Nat.div_lt_iff_lt_mul (by decide +kernel),Nat.div_lt_iff_lt_mul (by decide +kernel)]
    exact hi
  change (2^126 + i % 2^126) + ((i / 2^126) % 2^104) * 2^22 +
    (i / 2^126 / 2^104) * 2^26 ≤ 2^128
  omega

theorem listLower (p : Program) (valid : syntaxOK p) (small : Paid.size p ≤ 2^126)
    (xs : List Cell) (all : ∀ w r t, fits p w r t → (w,r,t) ∈ xs) :
    2^330 ≤ xs.length := by
  rw [← List.length_map (f := index)]
  apply coverLength
  intro i hi
  exact List.mem_map.mpr ⟨cell i,all _ _ _ (affordable p valid small i hi),distinct i⟩

theorem emptyLower (xs : List Cell) (all : ∀ w r t, fits [] w r t → (w,r,t) ∈ xs) :
    2^330 ≤ xs.length := by
  apply listLower [] _ _ xs all
  · simp [syntaxOK]
  · decide +kernel

#print axioms listLower
#print axioms emptyLower
end LatticePost.Fixed.Explicit
