import TargetSupport
import CoverageCounts

/-! Collision bound for exact syndromes. For a fixed pair of masks
    the rank proof lets us retain only 6h coordinates of the first
    additive vector, while retaining the entire second one. -/
namespace LatticePost.Density
open Classical PointMass ClassicalGame Transform Bounds Forgery Fork Fork.Ideal
noncomputable section
set_option exponentiation.threshold 40000

variable {w u : Nat}

abbrev Offset (u : Nat) := Tuple 1536 u
abbrev Source (w u : Nat) := Mask w × Offset u
abbrev World (u : Nat) := Matrix × Offset u × Offset u

def sources (w u : Nat) := product (tuples 1280 w) (tuples 1536 u)
def worlds (u : Nat) := product setups (product (tuples 1536 u) (tuples 1536 u))

def value (a : Matrix) (p : Source w u) : Relation :=
  fun i => residue (image a p.1 i + (p.2 i).val)

def same (p : Mask w × Mask w) (s : World u) : Prop :=
  value s.1 (p.1,s.2.1) = value s.1 (p.2,s.2.2)

private theorem delta (p : Mask w × Mask w) (s : World u) (e : same p s) (i : Fin 1536) :
    center (image s.1 p.1 i - image s.1 p.2 i) =
      center ((s.2.2 i).val - ((s.2.1 i).val : Int)) := by
  have h := congrArg Fin.val (congrFun e i)
  simp only [value,residue] at h
  unfold center
  omega

private theorem offsetUnique (le : u ≤ 8380417) (a : Matrix) (x : Mask w)
    (r t : Offset u) (e : value a (x,r) = value a (x,t)) : r = t := by
  funext i
  apply Fin.ext
  have h := congrArg Fin.val (congrFun e i)
  simp only [value,residue] at h
  omega

private theorem zerosWeight (z : List Bool) (k : Nat) :
    PointMass.weight 1 (k^6) z = k^(6*z.count false) := by
  rw [Nat.pow_mul]
  induction z with
  | nil => simp [PointMass.weight]
  | cons t z ih => cases t <;> rw [PointMass.weight,ih] <;> simp [Nat.pow_succ]

theorem jointCount (pos : 0 < w) (le : u ≤ 8380417) (p : Mask w × Mask w) :
    total (worlds u).xs (fun s => bit (same p s)*u^1536) * PointMass.weight 1 (8380417^6) (zeros p)
      ≤ (worlds u).xs.length * PointMass.weight 1 (u^6) (zeros p) := by
  let k := 6 * (zeros p).count false
  have hk : k ≤ 7680 := by
    have := List.count_le_length (a := false) (l := zeros p)
    have := zerosSize p
    unfold k
    omega
  obtain ⟨keep,read,sep⟩ := matrixRank pos p
  let code := fun s : World u =>
    ((fun i => s.1 (keep i)),(fun i => s.2.1 (read i)),s.2.2)
  have h := projection (worlds u).xs (worlds u).once (fun s => bit (same p s))
    (fun t => by by_cases h : same p t <;> simp [bit,h])
    (product (tuples (7680-k) 8380417) (product (tuples k u) (tuples 1536 u))) code (by
      rintro ⟨a,r,t⟩ ⟨b,s,v⟩ hs ht eq
      have first : same p (a,r,t) := by simpa [bit] using hs
      have second : same p (b,s,v) := by simpa [bit] using ht
      have back : t = v := congrArg (fun i => i.2.2) eq
      subst v
      have matEq : a = b := by
        apply sep
        · intro i; exact congrFun (congrArg Prod.fst eq) i
        · intro j
          have e : r (read j) = s (read j) := congrFun (congrArg (fun i => i.2.1) eq) j
          exact (delta p _ first _).trans ((by rw [e] :
            center ((t (read j)).val - ((r (read j)).val : Int)) =
            center ((t (read j)).val - ((s (read j)).val : Int))).trans (delta p _ second _).symm)
      subst b
      have off := offsetUnique le a p.1 r s (Eq.trans first (Eq.symm second))
      rw [off])
  rw [← scale,Nat.mul_right_comm,zerosWeight,zerosWeight,(worlds u).size]
  apply Nat.le_trans (Nat.mul_le_mul_right (u^1536) (Nat.mul_le_mul_right (8380417^k) h))
  have split (a b c : Nat) : a^(7680-k)*(c*b)*a^k = a^7680*b*c := by
    rw [Nat.mul_right_comm,← Nat.pow_add,Nat.sub_add_cancel hk]
    ac_rfl
  rw [split]
  have splitU (a b c : Nat) : a*b*c*b = a*(b*b)*c := by ac_rfl
  exact Nat.le_of_eq (splitU _ _ _)

def collisions (w u : Nat) (a : Matrix) :=
  corr (sources w u).xs (value a) (value a)

private theorem reorder (w u : Nat) :
    total (worlds u).xs (fun s => total (pairs (tuples 1280 w).xs)
      (fun p => bit (same p s))) = total setups.xs (collisions w u) := by
  rw [worlds,prodSum]
  apply eqSum
  intro a
  rw [commute, sumPairs,collisions,corr,sources,prodSum]
  apply eqSum
  intro x
  simp only [prodSum]
  rw [commute (tuples 1280 w).xs]
  rfl

theorem meanCollision (pos : 0 < w) (small : w ≤ 8380417) (le : u ≤ 8380417) :
    total setups.xs (fun a => 8380417^1536 * collisions w u a) *
      (u^6*w^5)^256 ≤
    setups.xs.length * (w^1280*u^1536)^2 * (8380417^6+u^6*w^5)^256 := by
  have h := averageClose (pairs (tuples 1280 w).xs) (worlds u).xs
    256 (w^5) (8380417^6) (u^6) zeros (fun p s => bit (same p s)*u^1536)
    zerosSize
    (sourceCountAt w (box w pos) (Nat.le_refl w) rfl (maskRank small))
    (jointCount pos le)
  rw [← scaleL,setups.size]
  simp only [← scale,reorder,pairLength,(tuples 1280 w).size,(worlds u).size] at h
  have lhs (a b c d : Nat) :
      a*b*(c*d)^256 = c^256*a*(b*d^256) := by rw [Nat.mul_pow]; ac_rfl
  have rhsSize (a b c : Nat) : a^2*(b*(c*c)) = b*(a*c)^2 := by
    rw [Nat.mul_pow,Nat.pow_two c]
    ac_rfl
  rw [lhs,rhsSize] at h
  rw [Nat.mul_pow (u^6),← Nat.pow_mul,show 6*256 = 1536 by decide]
  rw [← Nat.pow_mul] at h
  exact h

#print axioms jointCount
#print axioms meanCollision

end
end LatticePost.Density
