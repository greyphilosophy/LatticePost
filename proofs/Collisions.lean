import Moments

/-! Collision accounting before adaptive selection. Visiting a point is
    independent of its first reply. Winning there generally is not. -/
namespace LatticePost.Fork
open ClassicalGame PointMass ClassicalStep
open Classical
noncomputable section

variable {X V Y Z : Type} {n m l : Nat}
variable (hs : Space (Table X V) n) (vs : Space V m)

private theorem independent (x : X) (w : Table X V → Nat)
    (stableW : ∀ h v, w (put h x v) = w h) (f : V → Nat) :
    total hs.xs (fun h => w h * f (h x)) * m = total hs.xs w * total vs.xs f := by
  let test := fun a : Table X V × V => w a.1 * f a.2
  have e := reindex (product hs vs) (exchange x) (exchange x)
    (exchange_twice x) (exchange_twice x) test
  rw [prodSum,prodSum] at e
  simp only [test,exchange,stableW,constant,vs.size,← scaleL,← scale] at e
  exact (Nat.mul_comm _ _).trans e

private theorem cell (x : X) (f : V → Nat) :
    total hs.xs (fun h => f (h x)) * m = n * total vs.xs f := by
  simpa only [Nat.one_mul,constant,hs.size,Nat.mul_one] using
    independent hs vs x (fun _ => 1) (fun _ _ => rfl) f

def collide (F : V → Z) (u v : V) := bit (F u = F v)

def pairsEqual (F : V → Z) := total vs.xs fun u => total vs.xs (collide F u)

def badAt (p : Tree X V Y) (F : V → Z) (x : X) :=
  total hs.xs fun h => visits p x h * total hs.xs (fun g => collide F (h x) (g x))

theorem hitIndependent (p : Tree X V Y) (x : X) (h : Table X V) (v : V) :
    visits p x (put h x v) = visits p x h := by
  have e : ∀ y ∈ prior h x p, h y = put h x v y := by
    intro y mem
    have ne : y ≠ x := fun z => omitted h x p (z ▸ mem)
    simp [put,ne]
  simp only [visits,bit,(stable p h (put h x v) x e).2]

theorem collisionAt (p : Tree X V Y) (F : V → Z) (x : X) :
    badAt hs p F x * m^2 = total hs.xs (visits p x) * (n * pairsEqual vs F) := by
  let f := fun u => total hs.xs (fun g => collide F u (g x))
  have e := independent hs vs x (visits p x) (hitIndependent p x) f
  have pair : total vs.xs f * m = n * pairsEqual vs F := by
    rw [scale,pairsEqual,scaleL]
    exact eqSum _ (fun u => cell hs vs x (collide F u))
  change total hs.xs (fun h => visits p x h * f (h x)) * m^2 = _
  rw [Nat.pow_two,← Nat.mul_assoc,e,Nat.mul_assoc,pair]

theorem allCollisions (xs : Space X l) (p : Tree X V Y) (F : V → Z) (q : Nat)
    (budget : ∀ h, (reads h p).length ≤ q) :
    total xs.xs (badAt hs p F) * m^2 ≤ q*n^2*pairsEqual vs F := by
  have le : total xs.xs (fun x => total hs.xs (visits p x)) ≤ n*q := by
    rw [commute]
    exact Nat.le_trans (boundSum _ _ _ (fun h => Nat.le_trans (visitsLe xs p h) (budget h)))
      (Nat.le_of_eq (congrArg (· * q) hs.size))
  rw [scale]
  simp only [collisionAt hs vs,← scale]
  apply Nat.le_trans (Nat.mul_le_mul_right _ le)
  exact Nat.le_of_eq (by rw [Nat.pow_two]; ac_rfl)

#print axioms hitIndependent
#print axioms allCollisions

/-- Take a second run only at the point named by a successful first
    run. The count reserves a second table even for an early failure. -/
def double (solved : Table X V → Table X V → Nat) :=
  total hs.xs fun h => total hs.xs (solved h)

variable (p : Tree X V Y) (tag : Table X V → Option X) (F : V → Z)
    (solved : Table X V → Table X V → Nat)

def Extracts : Prop := ∀ h g x, tag h = some x →
  tag (replay p x h g) = some x → F (h x) ≠ F (g x) → solved h g = 1

theorem splitJoint (xs : Space X l) (named : Named p tag) (extract : Extracts p tag F solved) :
    joint hs p tag xs ≤ double hs solved + total xs.xs (badAt hs p F) := by
  let earned := fun x h => hit tag x h * total hs.xs (solved h)
  have bound (x : X) (h g : Table X V) :
      hit tag x h * hit tag x (replay p x h g) ≤
        hit tag x h * solved h g + visits p x h * collide F (h x) (g x) := by
    by_cases first : tag h = some x
    · by_cases second : tag (replay p x h g) = some x
      · by_cases same : F (h x) = F (g x)
        · simp [hit,visits,collide,bit,first,second,named _ _ first,same]
        · simp [hit,bit,first,second,extract h g x first second same]
      · simp [hit,bit,second]
    · simp [hit,bit,first]
  have b (x : X) :
      total hs.xs (fun h => hit tag x h * completions hs p tag x h) ≤
      total hs.xs (earned x) + badAt hs p F x := by
    unfold badAt
    rw [← plus]
    apply monotone
    intro h
    have u := monotone hs.xs (bound x h)
    rw [plus,← scaleL,← scaleL,← scaleL] at u
    exact u
  have le := monotone xs.xs b
  rw [plus,commute xs.xs hs.xs earned] at le
  apply Nat.le_trans le
  apply Nat.add_le_add_right
  apply monotone
  intro h
  unfold earned
  rw [← scale,hitSum]
  unfold won bit
  split <;> simp

/-- With n original tables and m seeds, divide by n²m² to get
    P(win)² ≤ q P(solve) + q² κ. -/
theorem forkBound (xs : Space X l) (q : Nat) (pos : 0 < n)
    (budget : ∀ h, (reads h p).length ≤ q) (named : Named p tag)
    (extract : Extracts p tag F solved) :
    (total hs.xs (won tag))^2 * m^2 ≤
      q * (double hs solved * m^2 + q*n^2*pairsEqual vs F) := by
  have le := Nat.le_trans (twoRuns hs p tag xs q pos budget named)
    (Nat.mul_le_mul_left q (splitJoint hs p tag F solved xs named extract))
  apply Nat.le_trans (Nat.mul_le_mul_right _ le)
  rw [Nat.mul_assoc,Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (allCollisions hs vs xs p F q budget) _)

#print axioms forkBound

end
end LatticePost.Fork
