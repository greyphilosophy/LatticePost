import Collisions

/-! Charge a repeat only at the winning input, before conditioning on a
    second win. The selected seed can be biased. The independent replay
    reply at that same input still has the full uniform distribution. -/
namespace LatticePost.Fork
open ClassicalGame PointMass ClassicalStep
open Classical
noncomputable section

variable {X V Y Z A : Type} {n m l : Nat}

def largest (f : A → Nat) : List A → Nat
  | [] => 0
  | a::xs => max (f a) (largest f xs)

theorem leLargest (f : A → Nat) (xs : List A) (a : A) (mem : a ∈ xs) :
    f a ≤ largest f xs := by
  induction xs with
  | nil => contradiction
  | cons b ys ih =>
    rw [largest]
    cases List.mem_cons.mp mem with
    | inl e => subst b; exact Nat.le_max_left _ _
    | inr h => exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem largestLe (f : A → Nat) (xs : List A) (k : Nat) (h : ∀ a, f a ≤ k) :
    largest f xs ≤ k := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih => rw [largest]; exact Nat.max_le.mpr ⟨h a,ih⟩

variable (hs : Space (Table X V) n) (vs : Space V m)

def multiplicity (F : V → Z) (u : V) := total vs.xs (collide F u)
def maxBucket (F : V → Z) := largest (multiplicity vs F) vs.xs

theorem maxBucketLe (F : V → Z) : maxBucket vs F ≤ m := by
  apply largestLe
  intro v
  have h := boundSum vs.xs (collide F v) 1 (fun _ => by unfold collide bit; split <;> decide)
  rwa [vs.size,Nat.mul_one] at h

/-- Exact collision count for a *fixed first table*. No assumption on
    how the first run chose the point x, or on the law of its reply h x. -/
theorem selectedCell (F : V → Z) (h : Table X V) (x : X) :
    total hs.xs (fun g => collide F (h x) (g x)) * m = n * multiplicity vs F (h x) :=
  cell hs vs x (collide F (h x))

variable (p : Tree X V Y) (tag : Table X V → Option X) (F : V → Z)
    (solved : Table X V → Table X V → Nat)

/-- The full first-run outcome chooses one point, or none on a loss.
    Count every second table, even those where replay would not win. -/
def selectedMass (h : Table X V) : Nat :=
  match tag h with
  | none => 0
  | some x => multiplicity vs F (h x)

theorem chargeAtWinner (xs : Space X l) (extract : Extracts p tag F solved) (h : Table X V) :
    total xs.xs (fun x => hit tag x h * completions hs p tag x h) * m ≤
      total hs.xs (solved h) * m + n * selectedMass vs tag F h := by
  unfold hit selectedMass
  cases first : tag h with
  | none => simp [bit,constant]
  | some x =>
    simp only [Option.some.injEq]
    rw [single xs x (fun y => completions hs p tag y h)]
    have bound (g : Table X V) :
        hit tag x (replay p x h g) ≤ solved h g + collide F (h x) (g x) := by
      by_cases second : tag (replay p x h g) = some x
      · by_cases same : F (h x) = F (g x)
        · simp [hit,collide,bit,second,same]
        · simp [hit,bit,second,extract h g x first second same]
      · simp [hit,bit,second]
    have hsum := Nat.mul_le_mul_right m (monotone hs.xs bound)
    rw [plus,Nat.add_mul,selectedCell hs vs] at hsum
    exact hsum

/-- Stronger intermediate form. The loss uses the actual multiplicity
    of the first win's polynomial and vanishes on every first-run loss. -/
theorem selectedFork (xs : Space X l) (q : Nat) (pos : 0 < n)
    (budget : ∀ h, (reads h p).length ≤ q) (named : Named p tag)
    (extract : Extracts p tag F solved) :
    (total hs.xs (won tag))^2 * m ≤ q * (double hs solved * m +
      n * total hs.xs (selectedMass vs tag F)) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (twoRuns hs p tag xs q pos budget named))
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have le := monotone hs.xs (chargeAtWinner hs vs p tag F solved xs extract)
  rw [← scale,plus,← scale,← scaleL,commute hs.xs xs.xs] at le
  exact le

theorem massLe (h : Table X V) :
    selectedMass vs tag F h ≤ won tag h * maxBucket vs F := by
  unfold selectedMass won
  cases tag h with
  | none => simp
  | some x =>
    simp only [Option.isSome_some,bit,if_true,Nat.one_mul]
    exact leLargest _ _ _ (vs.all _)

/-- For a fixed expansion F the loss is at most P(win) times the
    largest probability of a polynomial. No balanced-map hypothesis. -/
theorem peakFork (xs : Space X l) (q : Nat) (pos : 0 < n)
    (budget : ∀ h, (reads h p).length ≤ q) (named : Named p tag)
    (extract : Extracts p tag F solved) :
    (total hs.xs (won tag))^2 * m ≤ q * (double hs solved * m +
      n * (total hs.xs (won tag) * maxBucket vs F)) := by
  have le := monotone hs.xs (massLe vs tag F)
  rw [← scale] at le
  exact Nat.le_trans (selectedFork hs vs p tag F solved xs q pos budget named extract)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _))

#print axioms selectedCell
#print axioms chargeAtWinner
#print axioms selectedFork
#print axioms peakFork

end
end LatticePost.Fork
