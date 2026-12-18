import Std

/-!
Verification with arbitrary proof-dependent preprocessing independent of the
oracle. Each node asks an arbitrary question with a declared list of labels.
The response in alternate world i is unchanged for questions missing label i.
Each tree represents one fixed certificate and random tape. No length bound
on certificates or on the local computation inside a tree is used.
-/
namespace LatticePost.ProofQuery
set_option exponentiation.threshold 50000
set_option maxHeartbeats 2500000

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

theorem charge (f g : Nat → Nat) (n m : Nat) (h : ∀ i, i < n → m ≤ f i + g i) :
    n * m ≤ total f n + total g n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have := ih (fun i e => h i (by omega))
    have := h n (by omega)
    rw [total,total,Nat.succ_mul]; omega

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

inductive Tree (Q R : Type) where
  | stop (accept : Bool)
  | ask (question : Q) (next : R → Tree Q R)

variable {Q R : Type}

def accept (v : Q → R) : Tree Q R → Nat
  | .stop a => if a then 1 else 0
  | .ask q k => accept v (k (v q))

def spent (v : Q → R) (labels : Q → List Nat) : Tree Q R → Nat
  | .stop _ => 0
  | .ask q k => (labels q).length + spent v labels (k (v q))

def exposure (v : Q → R) (labels : Q → List Nat) (i : Nat) : Tree Q R → Nat
  | .stop _ => 0
  | .ask q k => hits (labels q) i + exposure v labels i (k (v q))

theorem binary (v : Q → R) (t : Tree Q R) : accept v t ≤ 1 := by
  induction t with
  | stop a => rw [accept]; split <;> omega
  | ask q k ih => exact ih (v q)

def LocalAt (v w : Q → R) (labels : Q → List Nat) (i : Nat) :=
  ∀ q, i ∉ labels q → v q = w q

theorem oneTape (v w : Q → R) (labels : Q → List Nat) (i : Nat)
    (same : LocalAt v w labels i) (t : Tree Q R) :
    accept v t ≤ accept w t + exposure v labels i t := by
  induction t with
  | stop a => simp [accept,exposure]
  | ask q k ih =>
    by_cases e : i ∈ labels q
    · have he := hitPositive e
      have ht := binary v (.ask q k)
      rw [exposure]
      omega
    · have := ih (v q)
      rw [accept,accept,exposure,← same q e]
      omega

theorem tapeBudget (v : Q → R) (labels : Q → List Nat) (n : Nat) (t : Tree Q R) :
    total (fun i => exposure v labels i t) n ≤ spent v labels t := by
  induction t with
  | stop a =>
    exact Nat.le_trans (totalBound _ n 0 (fun _ _ => Nat.le_refl 0)) (by simp [spent])
  | ask q k ih =>
    simp only [exposure,spent]
    rw [addTotal]
    exact Nat.add_le_add (manyMarks _ _) (ih (v q))

def score (v : Q → R) (ts : List (Tree Q R)) := (ts.map (accept v)).sum
def cost (v : Q → R) (labels : Q → List Nat) (ts : List (Tree Q R)) :=
  (ts.map (spent v labels)).sum
def views (v : Q → R) (labels : Q → List Nat) (ts : List (Tree Q R)) (i : Nat) :=
  (ts.map (exposure v labels i)).sum

theorem coupled (v w : Q → R) (labels : Q → List Nat) (i : Nat)
    (same : LocalAt v w labels i) (ts : List (Tree Q R)) :
    score v ts ≤ score w ts + views v labels ts i := by
  induction ts with
  | nil => simp [score,views]
  | cons t ts ih =>
    have h := oneTape v w labels i same t
    simp only [score,views,List.map_cons,List.sum_cons] at *
    omega

theorem allBudget (v : Q → R) (labels : Q → List Nat) (n : Nat) (ts : List (Tree Q R)) :
    total (views v labels ts) n ≤ cost v labels ts := by
  induction ts with
  | nil =>
    exact Nat.le_trans (totalBound _ n 0 (fun _ _ => Nat.le_refl 0)) (by simp [cost])
  | cons t ts ih =>
    have eq : views v labels (t::ts) =
        fun i => exposure v labels i t + views v labels ts i := by
      funext i; simp [views]
    rw [eq,addTotal]
    exact Nat.add_le_add (tapeBudget v labels n t) ih

/-- If there are n disjoint alternatives, the base acceptance surplus per tape
    times n lower bounds the cost paid on the base world alone. -/
theorem bound (v : Q → R) (alt : Nat → Q → R) (labels : Q → List Nat)
    (n : Nat) (same : ∀ i, i < n → LocalAt v (alt i) labels i)
    (ts : List (Tree Q R)) (s : Nat) (sound : ∀ i, i < n → score (alt i) ts ≤ s) :
    n * score v ts ≤ n * s + cost v labels ts := by
  have h := charge (fun i => score (alt i) ts) (views v labels ts) n (score v ts)
    (fun i e => coupled v (alt i) labels i (same i e) ts)
  exact Nat.le_trans h (Nat.add_le_add (totalBound _ n s sound) (allBudget _ _ _ _))

theorem deterministic (v : Q → R) (alt : Nat → Q → R) (labels : Q → List Nat)
    (n : Nat) (same : ∀ i, i < n → LocalAt v (alt i) labels i)
    (t : Tree Q R) (yes : accept v t = 1) (no : ∀ i, i < n → accept (alt i) t = 0) :
    n ≤ spent v labels t := by
  have h := bound v alt labels n same [t] 0 (by
    intro i e; simp [score,no i e])
  simpa [score,yes,cost] using h

theorem randomized (v : Q → R) (alt : Nat → Q → R) (labels : Q → List Nat)
    (n : Nat) (same : ∀ i, i < n → LocalAt v (alt i) labels i)
    (ts : List (Tree Q R)) (yes : 2*ts.length ≤ 3*score v ts)
    (no : ∀ i, i < n → 3*score (alt i) ts ≤ ts.length) :
    n * ts.length ≤ 3 * cost v labels ts := by
  have a := bound v alt labels n same ts (ts.length/3)
    (fun i e => by have := no i e; omega)
  have b := Nat.mul_le_mul_left n yes
  have c := Nat.mul_le_mul_left n (show 3*(ts.length/3) ≤ ts.length by omega)
  rw [Nat.mul_left_comm n 2, Nat.mul_left_comm n 3] at b
  rw [Nat.mul_left_comm n 3] at c
  omega

theorem sizes : 3 * 2^128 < 2^1280 ∧
    3 * 2^11518 < 2^11520 ∧ 36 * (2^5757)^2 < 2^11520 ∧
    36 * (2^637)^2 < 2^1280 := by decide +kernel

#print axioms oneTape
#print axioms allBudget
#print axioms bound
#print axioms deterministic
#print axioms randomized
#print axioms sizes
end LatticePost.ProofQuery
