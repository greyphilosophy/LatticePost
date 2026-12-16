import SyndromeCounts

/-! For almost every uniform matrix the difference set covers every
    syndrome, simultaneously. No computation bound or selection rule
    for finding a representation is implied. -/
namespace LatticePost.Density
open Classical PointMass ClassicalGame Transform Bounds Forgery Fork Fork.Ideal
noncomputable section
set_option exponentiation.threshold 40000

open scoped Lean.Grind

def W := 524092
def U := 724482
def G := 8380417^1536
def N := W^1280*U^1536
def price := U^6*W^5
def cost (a : Matrix) := G*collisions W U a
def heavy (a : Matrix) : Prop := 3*N^2 ≤ 2*cost a
def exceptions {X : Type} (xs : List X) (c : X → Nat) (b : Nat) :=
  total xs (fun a => bit (3*b ≤ 2*c a))

theorem parameters :
    (8380417^6 + price)^256 * 2^65 < price^256 * (2^65+1) ∧
    2*G*2^18893 < N ∧ G < N := by
  unfold price G N U W
  decide +kernel

private theorem lower (a : Matrix) : N^2 ≤ cost a :=
  minimum (sources W U) targets (value a)

private theorem scaleMean {x y a b k : Nat} (p : 0 < y) (h : x*a ≤ y*b)
    (cut : b*k < a*(k+1)) :
    x*k < y*(k+1) := by
  have lt := Nat.mul_lt_mul_of_pos_left cut p
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at lt
  have bound := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k h) lt
  rw [Nat.mul_right_comm x a k,Nat.mul_right_comm y a] at bound
  exact Nat.lt_of_mul_lt_mul_right bound

private theorem tail {X : Type} (xs : List X) (c : X → Nat) (b : Nat)
    (low : ∀ a, b ≤ c a) (p : 0 < xs.length*b) {num den : Nat}
    (avg : total xs c * den ≤ xs.length*b*num)
    (cut : num*2^65 < den*(2^65+1)) :
    exceptions xs c b*2^64 < xs.length := by
  have h := upperTail xs c b (2^65) low (scaleMean p avg cut)
  unfold exceptions
  omega

theorem failure :
    exceptions setups.xs (fun a => 8380417^1536 * collisions W U a)
      ((W^1280*U^1536)^2) * 2^64 < setups.xs.length := by
  have p : 0 < setups.xs.length * (W^1280*U^1536)^2 := by
    rw [setups.size]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos
      (Nat.lt_of_le_of_lt (Nat.zero_le _) parameters.2.2))
  exact tail setups.xs (fun a => 8380417^1536 * collisions W U a) ((W^1280*U^1536)^2)
    lower p (meanCollision (w := W) (u := U) (by decide) (by decide) (by decide))
    parameters.1

def translate (t : Relation) (y : Relation) : Relation := fun i => t i + y i

theorem shiftInj (t x y : Relation) (e : translate t x = translate t y) : x = y := by
  funext i
  have h := congrFun e i
  unfold translate at h
  grind -cutsat

def countAt (a : Matrix) (t : Relation) :=
  corr (sources W U).xs (value a) (translate t ∘ value a)

private theorem abundant {n g c k b : Nat}
    (size : 2*g*b < n) (light : ¬ 3*n^2 ≤ 2*(g*c)) (cross : 2*n^2 ≤ g*(c+k)) :
    b*n < k := by
  rw [Nat.mul_add] at cross
  have pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) size
  have h := Nat.mul_lt_mul_of_pos_right size pos
  rw [← Nat.pow_two,Nat.mul_assoc (2*g),Nat.mul_assoc 2 g] at h
  apply Nat.lt_of_mul_lt_mul_left (a := 2*g)
  rw [Nat.mul_assoc 2,Nat.mul_assoc 2 g k]
  omega

/-- The same exceptional set works for every target, including targets
    dependent on the matrix, sixth column and challenge polynomial. -/
theorem manyPairs (a : Matrix) (good : ¬ heavy a) (t : Relation) :
    2^18893*N < countAt a t :=
  abundant parameters.2.1 good (overlap (sources W U) targets (value a)
    (translate t) (shiftInj t))

#print axioms parameters
#print axioms failure
#print axioms shiftInj
#print axioms manyPairs

end
end LatticePost.Density
