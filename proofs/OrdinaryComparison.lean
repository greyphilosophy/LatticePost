import KeyOnly

/-! One-sided comparison for fresh-frame unforgeability in the
    classical expanded-key game. Integer counts share a denominator.
    No computational assumption is an axiom of the formalization. -/
namespace LatticePost.Ordinary
open Classical PointMass ClassicalGame Transform Bounds Forgery
noncomputable section
set_option exponentiation.threshold 42000

variable {q s : Nat}

def games (gs : List (Case q s)) := gs.map model

theorem mixedUniform (gs : List (Case q s)) :
    total gs uniform = total (games gs) targetCount * lifts := by
  rw [games,sumMap,scale]
  exact Fork.eqSum _ uniformEq

/-- Each of the next five counts is normalized by denominator.
    firstGap and secondGap are advantages of two different MLWE tests. -/
def denominator (gs : List (Case q s)) := trials (games gs) * 8380417^1536 * lifts
def lp (gs : List (Case q s)) := total (games gs) honestCount * 8380417^1536 * lifts
def firstGap (gs : List (Case q s)) := advantage (games gs) * lifts
def digestCost (gs : List (Case q s)) := total (games gs) collisionCount * 9^2816 * lifts
def ordinary (gs : List (Case q s)) := total gs keyOnly * 8380417^1536
def secondGap (gs : List (Case q s)) :=
  gap (ordinary gs) (total gs uniform * 9^2816)

theorem positive (gs : List (Case q s)) (pos : 0 < gs.length) : 0 < denominator gs := by
  unfold denominator trials games lifts
  rw [List.length_map]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pos
    (Nat.mul_pos (Nat.pow_pos (by decide)) (populationPositive _)))
    (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))

private theorem combine {x a c z r w k n charge scale y b : Nat}
    (old : x*scale ≤ (a+c*w+z*w)*scale + n*r*charge)
    (eq : b = z*k) :
    x*k*scale ≤
      (y + a*k + gap y (b*w) + c*w*k)*scale + n*r*k*charge := by
  have bound : z*w*k ≤ y + gap y (b*w) := by
    rw [eq,Nat.mul_right_comm]
    unfold gap
    omega
  have h := Nat.mul_le_mul_right k old
  rw [Nat.mul_right_comm x,Nat.add_mul,Nat.mul_right_comm _ scale,
    Nat.mul_right_comm _ charge,Nat.add_mul _ _ k,Nat.add_mul a _ k] at h
  apply Nat.le_trans h
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  omega

/-- P_LP ≤ P_ordinary + Adv₁ + Adv₂ + P_collision + T(2Q+T)/2^2303.
    The ordinary reader has no signing oracle. -/
theorem comparison (gs : List (Case q s)) (pos : 0 < gs.length) :
    lp gs * 2^2303 ≤
      (ordinary gs + firstGap gs + secondGap gs + digestCost gs) * 2^2303 +
        denominator gs * charge (q+1) (512*s) := by
  have p : 0 < (games gs).length := by rw [games,List.length_map]; exact pos
  exact combine (y := ordinary gs) (numericalForgery (games gs) p) (mixedUniform gs)

private theorem cap {v : Nat} (h : q+1 ≤ 2^v) (t : s ≤ 2^v)
    (num : charge (2^v) (512*2^v) * 2^2028 ≤ 2^2303) :
    charge (q+1) (512*s) * 2^2028 ≤ 2^2303 := by
  have le := Nat.mul_le_mul_left 512 t
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul le
    (Nat.add_le_add (Nat.mul_le_mul_left 2 h) le))) num

private theorem addLoss {x y d cost k n : Nat}
    (h : x*n ≤ y*n + d*cost) (loss : cost*k ≤ n) (pos : 0 < n) :
    x*k ≤ y*k + d := by
  apply Nat.le_of_mul_le_mul_right (c := n) _ pos
  rw [Nat.mul_right_comm x,Nat.add_mul,Nat.mul_right_comm y]
  have hh := Nat.mul_le_mul_right k h
  rw [Nat.add_mul,Nat.mul_assoc d] at hh
  exact Nat.le_trans hh (Nat.add_le_add_left (Nat.mul_le_mul_left d loss) _)

theorem at128 (gs : List (Case q s)) (pos : 0 < gs.length)
    (h : q+1 ≤ 2^128) (t : s ≤ 2^128) :
    lp gs * 2^2028 ≤
      (ordinary gs + firstGap gs + secondGap gs + digestCost gs) * 2^2028 +
        denominator gs :=
  addLoss (comparison gs pos) (cap h t (by decide +kernel)) (by decide +kernel)

#print axioms mixedUniform
#print axioms positive
#print axioms comparison
#print axioms at128

end
end LatticePost.Ordinary
