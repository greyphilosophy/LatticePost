import Std

/-!
Finite counting for the point-mass argument. Lists are uniform sample spaces,
with repeated entries counting separate equiprobable draws. Everything uses
natural numbers so statements with positive denominators can be read directly
as probability inequalities by cross multiplication.
-/
namespace LatticePost.PointMass
variable {X Y : Type}

def total (xs : List X) (f : X → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => f x + total rest f

theorem monotone (xs : List X) {f g : X → Nat} (h : ∀ x, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x _ ih => exact Nat.add_le_add (h x) ih

theorem plus (xs : List X) (f g : X → Nat) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [total, ih]; ac_rfl

theorem scale (xs : List X) (f : X → Nat) (c : Nat) :
    total xs f * c = total xs (fun x => f x * c) := by
  induction xs with
  | nil => simp [total]
  | cons _ _ ih => simp only [total, Nat.add_mul, ih]

theorem constant (xs : List X) (c : Nat) :
    total xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [total]
  | cons x _ ih => simp only [total, ih,List.length_cons, Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem commute (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total,constant]
  | cons x rest ih => simp only [total, ih, plus]

private theorem twiceLe (a b : Nat) : a*b + a*b ≤ a*a+b*b := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm k a]
    omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm k b]
    omega

/-- The finite average step in §4, without real square roots. -/
theorem squareSum (xs : List X) (f : X → Nat) :
    (total xs f)^2 ≤ xs.length * total xs (fun a => (f a)^2) := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have cross := monotone xs (fun x => twiceLe (f x) (f a))
    rw [plus, plus, constant, ← scale] at cross
    simp only [List.length_cons, total, Nat.pow_two, Nat.add_mul, Nat.mul_add,
      Nat.one_mul, Nat.mul_comm (f a) (total xs f)] at *
    omega

def bit (p : Prop) [Decidable p] : Nat := if p then 1 else 0

/-- Count ordered pairs, the sampling law of two independent draws. -/
def pairs (xs : List X) : List (X × X) := xs.flatMap fun x => xs.map fun y => (x,y)

theorem sumAppend (xs ys : List X) (f : X → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x _ ih => simp only [List.cons_append,total,ih,Nat.add_assoc]

theorem sumMap (xs : List X) (f : X → Y) (g : Y → Nat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons,total,ih]

theorem sumPairs (xs : List X) (f : X × X → Nat) :
    total (pairs xs) f = total xs (fun x => total xs (fun y => f (x,y))) := by
  suffices h : ∀ ys : List X, total (ys.flatMap fun x => xs.map fun y => (x,y)) f =
      total ys (fun x => total xs (fun y => f (x,y))) from h xs
  intro ys
  induction ys with
  | nil => rfl
  | cons x _ ih => simp only [List.flatMap_cons,sumAppend, sumMap, ih, total]

theorem pairLength (xs : List X) : (pairs xs).length = xs.length ^ 2 := by
  have h := sumPairs xs (fun _ => 1)
  simpa only [constant, Nat.mul_one, Nat.pow_two] using h

theorem squaredHits (xs : List X) (hit : X → Nat) :
    (total xs hit)^2 = total (pairs xs) (fun p => hit p.1 * hit p.2) := by
  rw [sumPairs, Nat.pow_two, scale]
  apply congrArg (total xs)
  funext x
  rw [Nat.mul_comm, scale]
  simp only [Nat.mul_comm]

/- Each word records which simultaneous NTT coordinates are zero. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (true :: ·) ++ (words n).map (false :: ·)

theorem contains (z : List Bool) : z ∈ words z.length := by
  induction z with
  | nil => simp [words]
  | cons b z ih =>
    cases b <;> simp [words, ih]

theorem termLe (xs : List X) (f : X → Nat) {x : X} (hx : x ∈ xs) :
    f x ≤ total xs f := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [total]
    rcases List.mem_cons.mp hx with e|h
    · rw [e]; omega
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-- Assign a weight to each zero coordinate and a second weight to each other one. -/
def weight (a b : Nat) : List Bool → Nat
  | [] => 1
  | t :: z => weight a b z * (if t then a else b)

theorem combine (a b c d : Nat) (z : List Bool) :
    weight a b z * weight c d z = weight (a*c) (b*d) z := by
  induction z with
  | nil => simp [weight]
  | cons t _ ih => cases t <;> simp only [weight, Bool.false_eq_true, if_true,if_false, ← ih] <;> ac_rfl

theorem flat (a : Nat) (z : List Bool) : weight a a z = a^z.length := by
  induction z with
  | nil => simp [weight]
  | cons t _ ih => simp [weight, ih, Nat.pow_succ]

/-- Sum over patterns by the product rule. This accounts for every binomial
    multiplicity without computing a single binomial coefficient. -/
theorem wordSum (a b n : Nat) : total (words n) (weight a b) = (a+b)^n := by
  induction n with
  | zero => simp [words,weight,total]
  | succ n ih =>
    rw [words, sumAppend, sumMap, sumMap, Nat.pow_succ, Nat.mul_add, ← ih, scale, scale]
    simp [weight]

/-- Combine the two algebraic counting hypotheses in §4, using integers.
    X indexes ordered mask pairs and Y indexes matrices. For each x, label x
    is the exact common-zero pattern. The source bound can instead be proved
    for the larger event in which only the designated zeros are required.

    With d true bits, the source multiplier is s^d. The row bound is
    q^(n-d) times the number of close matrices ≤ (# matrices) r^(n-d).
    At the LatticePost parameters s = S_min^5, q = modulus^6, r = window^6.
-/
theorem averageClose (xs : List X) (ys : List Y) (n s q r : Nat)
    (label : X → List Bool) (hits : X → Y → Nat)
    (shape : ∀ x, (label x).length = n)
    (source : ∀ z, total xs (fun x => bit (label x = z)) * weight s 1 z ≤ xs.length)
    (rows : ∀ x, total ys (hits x) * weight 1 q (label x) ≤
        ys.length * weight 1 r (label x)) :
    total ys (fun y => total xs (fun x => hits x y)) * (q*s)^n ≤
      xs.length * ys.length * (q + r*s)^n := by
  let cost := fun z => weight s 1 z * (ys.length * weight q (r*s) z)
  have localBound (x : X) :
      total ys (hits x) * (q*s)^n ≤ cost (label x) := by
    have denom : weight 1 q (label x) * weight (q*s) s (label x) = (q*s)^n := by
      rw [combine, Nat.one_mul, flat, shape]
    have numer : weight 1 r (label x) * weight (q*s) s (label x) =
        weight s 1 (label x) * weight q (r*s) (label x) := by
      rw [combine, combine, Nat.one_mul, Nat.one_mul, Nat.mul_comm s q]
    rw [← denom, ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (rows x))
    rw [Nat.mul_assoc, numer]
    unfold cost
    exact Nat.le_of_eq (by ac_rfl)
  rw [← commute xs ys hits, scale]
  apply Nat.le_trans (monotone xs localBound)
  let bill := fun (x : X) (z : List Bool) => bit (label x = z) * cost z
  have charge (x : X) : cost (label x) ≤ total (words n) (bill x) := by
    have mem := contains (label x)
    rw [shape] at mem
    simpa only [bill, bit, if_true, Nat.one_mul] using termLe _ (bill x) mem
  apply Nat.le_trans (monotone xs charge)
  rw [commute xs (words n) bill, ← wordSum, Nat.mul_comm (xs.length * ys.length), scale]
  apply monotone
  intro z
  unfold bill cost
  rw [← scale, ← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (source z))
  exact Nat.le_of_eq (by ac_rfl)

/-- A common denominator for a profile chosen after seeing the matrix.
    Each unused profile contributes its number of draws. -/
theorem threeProfiles (ks : List X) (n m l den num : Nat) (p q r f : X → Nat)
    (hp : total ks p * den ≤ n^2 * ks.length * num)
    (hq : total ks q * den ≤ m^2 * ks.length * num)
    (hr : total ks r * den ≤ l^2 * ks.length * num)
    (hf : ∀ a, f a ^ 2 ≤ p a * (m*l)^2 + q a * (n*l)^2 + r a * (n*m)^2) :
    (total ks f)^2 * den ≤ (ks.length * (n*(m*l)))^2 * (3*num) := by
  apply Nat.le_trans (Nat.mul_le_mul_right den (squareSum ks f))
  rw [Nat.mul_assoc]
  have h := Nat.mul_le_mul_right den (monotone ks hf)
  rw [plus, plus, ← scale, ← scale, ← scale, Nat.add_mul, Nat.add_mul,
    Nat.mul_right_comm _ ((m*l)^2) den, Nat.mul_right_comm _ ((n*l)^2) den,
    Nat.mul_right_comm _ ((n*m)^2) den] at h
  have all := Nat.le_trans h (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right ((m*l)^2) hp) (Nat.mul_le_mul_right ((n*l)^2) hq))
    (Nat.mul_le_mul_right ((n*m)^2) hr))
  apply Nat.le_trans (Nat.mul_le_mul_left ks.length all)
  apply Nat.le_of_eq
  simp only [Nat.mul_pow, Nat.pow_two ks.length, show 3*num = num+num+num by omega,
    Nat.mul_add]
  ac_rfl

theorem strictAverage {hits denom a b t : Nat} (pos : 0 < denom)
    (bound : hits^2 * b ≤ denom^2 * a) (slack : t^2 * a < b) :
    hits * t < denom := by
  apply (Nat.pow_lt_pow_iff_left (n := 2) (by decide)).mp
  apply Nat.lt_of_mul_lt_mul_right (a := b)
  rw [Nat.mul_pow, Nat.mul_right_comm]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (t^2) bound)
  rw [Nat.mul_assoc, Nat.mul_comm a (t^2)]
  exact Nat.mul_lt_mul_of_pos_left slack (Nat.pow_pos pos)

end LatticePost.PointMass
