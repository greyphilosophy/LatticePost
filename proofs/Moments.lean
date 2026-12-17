import Replay

/-! The classical two-run bound before accounting for challenge collisions.
The replay point is the actual input selected by the first successful run.
All counts are integers, with no conditioning on positive success. -/
namespace LatticePost.Fork
open ClassicalGame PointMass ClassicalStep
open Classical
noncomputable section

variable {X V Y A : Type} {n m l : Nat}

theorem eqSum (xs : List A) {f g : A → Nat} (e : ∀ a, f a = g a) :
    total xs f = total xs g := congrArg (total xs) (funext e)

theorem single (xs : Space X n) (x : X) (f : X → Nat) :
    total xs.xs (fun y => bit (x = y) * f y) = f x := by
  have z (ys : List X) (h : x ∉ ys) : total ys (fun y => bit (x = y) * f y) = 0 := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.mem_cons,not_or] at h
      rw [total,ih h.2]; simp [bit,h.1]
  have aux (ys : List X) (nd : ys.Nodup) (mem : x ∈ ys) :
      total ys (fun y => bit (x = y) * f y) = f x := by
    induction ys with
    | nil => contradiction
    | cons y ys ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
      by_cases e : x = y
      · subst y; rw [total,z ys fresh]; simp [bit]
      · have hx := (List.mem_cons.mp mem).resolve_left e
        rw [total,ih rest hx]; simp [bit,e]
  exact aux _ xs.once (xs.all x)

theorem supportSquare (xs : List A) (vis : A → Nat) (f : A → Nat)
    (support : ∀ a, vis a = 0 → f a = 0) :
    (total xs f)^2 ≤ total xs vis * total xs (fun a => (f a)^2) := by
  let keep := fun a => decide (vis a ≠ 0)
  have eq (ys : List A) (g : A → Nat) (s : ∀ a, vis a = 0 → g a = 0) :
      total (ys.filter keep) g = total ys g := by
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      by_cases h : vis a = 0
      · simp [keep,h,total,s a h] at ih ⊢; exact ih
      · simp [keep,h,total] at ih ⊢; exact ih
  have le (ys : List A) : (ys.filter keep).length ≤ total ys vis := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons a ys ih =>
      rw [List.filter_cons,total]
      split
      · rename_i h
        have : vis a ≠ 0 := of_decide_eq_true h
        rw [List.length_cons]; omega
      · omega
  have sq := squareSum (xs.filter keep) f
  rw [eq _ f support,eq _ _ (fun a h => by rw [support a h])] at sq
  exact Nat.le_trans sq (Nat.mul_le_mul_right _ (le xs))

def visits (p : Tree X V Y) (x : X) (h : Table X V) := bit (x ∈ reads h p)
def hit (tag : Table X V → Option X) (x : X) (h : Table X V) := bit (tag h = some x)
def won (tag : Table X V → Option X) (h : Table X V) := bit ((tag h).isSome = true)

theorem hitSum (xs : Space X l) (tag : Table X V → Option X) (h : Table X V) :
    total xs.xs (fun x => hit tag x h) = won tag h := by
  unfold hit won
  cases tag h with
  | none => simp [bit,constant]
  | some x => simpa [bit] using single xs x (fun _ => 1)

theorem visitsLe (xs : Space X l) (p : Tree X V Y) (h : Table X V) :
    total xs.xs (fun x => visits p x h) ≤ (reads h p).length := by
  have aux (ys : List X) : total xs.xs (fun x => bit (x ∈ ys)) ≤ ys.length := by
    induction ys with
    | nil => simp [bit,constant]
    | cons y ys ih =>
      have le (x : X) : bit (x ∈ y::ys) ≤ bit (y = x)*1 + bit (x ∈ ys) := by
        by_cases he : y = x
        · subst y; simp [bit]
        · simp [bit,Ne.symm he,he]
      have b := monotone xs.xs le
      rw [plus,single xs y (fun _ => 1)] at b
      rw [List.length_cons]; omega
  exact aux _

variable (hs : Space (Table X V) n) (p : Tree X V Y) (tag : Table X V → Option X)

def completions (x : X) (h : Table X V) :=
  total hs.xs fun g => hit tag x (replay p x h g)

theorem average (x : X) (f : Table X V → Nat) :
    total hs.xs (fun h => total hs.xs (fun g => f (replay p x h g))) =
      total hs.xs f * n := by
  have e := reindex (product hs hs) (swap p x) (swap p x) (swapTwice p x) (swapTwice p x)
    (fun a => f a.1)
  rw [prodSum,prodSum] at e
  simp only [swap,constant,hs.size,← scaleL] at e
  rw [Nat.mul_comm]
  exact e

theorem secondMoment (x : X) :
    total hs.xs (fun h => (completions hs p tag x h)^2) =
      total hs.xs (fun h => hit tag x h * completions hs p tag x h) * n := by
  rw [← average hs p x]
  apply eqSum
  intro h
  have e (g : Table X V) :
      completions hs p tag x (replay p x h g) = completions hs p tag x h := by
    simp only [completions,replayAgain]
  simp only [e,← scale,Nat.pow_two]
  rfl

def joint (xs : Space X l) :=
  total xs.xs fun x => total hs.xs fun h => hit tag x h * completions hs p tag x h

def Named := ∀ h x, tag h = some x → x ∈ reads h p

private theorem cancel {w j t q : Nat} (pos : 0 < t)
    (h : (w*t)^2 ≤ (t*q)*(j*t)) : w^2 ≤ q*j := by
  apply Nat.le_of_mul_le_mul_right (c := t^2) _ (Nat.pow_pos pos)
  rw [Nat.mul_pow] at h
  exact Nat.le_trans h (Nat.le_of_eq (by rw [Nat.pow_two]; ac_rfl))

/-- Count the first and second moments over (point, original table).
    The adaptive choice is inside the sum. Only visited points contribute. -/
theorem twoRuns (xs : Space X l) (q : Nat) (pos : 0 < n)
    (budget : ∀ h, (reads h p).length ≤ q) (named : Named p tag) :
    (total hs.xs (won tag))^2 ≤ q * joint hs p tag xs := by
  have support (a : X × Table X V) (miss : visits p a.1 a.2 = 0) :
      completions hs p tag a.1 a.2 = 0 := by
    have out : a.1 ∉ reads a.2 p := by
      intro e; simp [visits,bit,e] at miss
    have zero (g : Table X V) : hit tag a.1 (replay p a.1 a.2 g) = 0 := by
      have ne : tag (replay p a.1 a.2 g) ≠ some a.1 :=
        fun h => out ((samePrefix p a.1 a.2 g).2.mp (named _ _ h))
      simp [hit,bit,ne]
    unfold completions
    rw [funext zero,constant,Nat.mul_zero]
  have cs := supportSquare (product xs hs).xs
    (fun a => visits p a.1 a.2) (fun a => completions hs p tag a.1 a.2) support
  rw [prodSum,prodSum,prodSum] at cs
  have mass : total xs.xs (fun x => total hs.xs (completions hs p tag x)) =
      total hs.xs (won tag) * n := by
    have eq (x : X) : total hs.xs (completions hs p tag x) =
        total hs.xs (hit tag x) * n := average hs p x _
    simp only [eq,← scale]
    rw [commute]
    simp only [hitSum]
  have bound : total xs.xs (fun x => total hs.xs (visits p x)) ≤ n*q := by
    rw [commute]
    exact Nat.le_trans (boundSum _ _ _ (fun h => Nat.le_trans (visitsLe xs p h) (budget h)))
      (Nat.le_of_eq (congrArg (· * q) hs.size))
  apply cancel pos
  rw [mass] at cs
  simp only [secondMoment,← scale] at cs
  exact Nat.le_trans cs (Nat.mul_le_mul_right _ bound)

#print axioms secondMoment
#print axioms twoRuns

end
end LatticePost.Fork
