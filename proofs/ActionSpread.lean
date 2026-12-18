import Overlap
import PostUniform

/-! Variance of the sum of absolute adjustments over the entire low
    column, retaining all overlap among positions in a row. -/
namespace LatticePost.Completion.Variance
open PointMass Fork.Ideal
open Transform (Index)
open ClassicalGame (Term)
open scoped Lean.Grind
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 90000
variable {A : Type} {N : Nat}

theorem fromRaw (xs : List A) (g : A → Nat) (l q v : Nat)
    (low : xs.length*l ≤ total xs g)
    (high : 4*total xs (fun x => g x*g x) ≤ xs.length*q)
    (gap : q ≤ 4*(l*l+v)) :
    spread xs (fun x => (g x : Int)) ≤ xs.length*xs.length*(v:Int) := by
  let n := xs.length
  let x := total xs g
  let y := total xs (fun a => g a*g a)
  have sq : n*n*(l*l) ≤ x*x := by
    rw [Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul low low
  have cap : n*y ≤ n*n*(l*l+v) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    rw [Nat.mul_left_comm, Nat.mul_assoc n n, Nat.mul_left_comm 4 n,
      Nat.mul_left_comm 4 n (l*l+v)]
    exact Nat.mul_le_mul_left n (Nat.le_trans high (Nat.mul_le_mul_left n gap))
  rw [Nat.mul_add] at cap
  have raw : n*y ≤ x*x+n*n*v := by omega
  have z := Int.ofNat_le.mpr raw
  rw [Int.natCast_add] at z
  simp only [spread,← Int.natCast_mul,castZ]
  unfold n x y at z
  omega

def absolute (idx : Fin N → Index → Fin N) (ts : List Term) (i : Fin N)
    (x : Tuple N 8192) : Int := magnitude (adjusted (idx i) (col i) ts x)

theorem coordinate (idx : Fin N → Index → Fin N) (layout : stride idx)
    (ts : List Term) (nd : (ts.map Prod.fst).Nodup) (len : ts.length ≤ 49)
    (l v : Nat) (gap : ts.length^2+22369621*ts.length ≤ 4*(l*l+v))
    (lower : ∀ bs : List Bool, bs.length = ts.length →
      (l : Int)*8192^ts.length ≤ signed bs magnitude) (i : Fin N) :
    spread (points N 8192) (absolute idx ts i) ≤
      (points N 8192).length*(points N 8192).length*(v:Int) := by
  have inj (a b) (e : idx i a = idx i b) : a = b := by
    have h := congrArg Fin.val e
    rw [layout,layout] at h
    exact Fin.ext (by omega)
  apply fromRaw _ (fun x => (adjusted (idx i) (col i) ts x).natAbs) l _ v _ _ gap
  · rw [show (points N 8192).length = 8192^N from (tuples N 8192).size]
    exact magnitudeFloor _ inj _ _ nd len l (lower _ (List.length_map _))
  · rw [show (points N 8192).length = 8192^N from (tuples N 8192).size]
    exact squareCap _ inj _ _ nd len

theorem overall (idx : Fin N → Index → Fin N) (layout : stride idx)
    (ts : List Term) (nd : (ts.map Prod.fst).Nodup) (len : ts.length ≤ 49)
    (l v : Nat) (gap : ts.length^2+22369621*ts.length ≤ 4*(l*l+v))
    (lower : ∀ bs : List Bool, bs.length = ts.length →
      (l : Int)*8192^ts.length ≤ signed bs magnitude) :
    spread (points N 8192) (aggregate (letters N) (absolute idx ts)) ≤
      (points N 8192).length*(points N 8192).length*((ts.length:Int)*N*v) := by
  have h := readK (by decide : 0 < 8192) (letters N) (absolute idx ts)
    (access idx ts) (cost idx layout ts) (by
      intro j i off x w
      exact congrArg magnitude (unchanged idx ts j i off x w))
  have q := leZ (letters N) (coordinate idx layout ts nd len l v gap lower)
  rw [constZ,show (letters N).length = N from (digits N).size] at q
  refine Int.le_trans h (Int.le_trans (Int.mul_le_mul_of_nonneg_left q
    (Int.natCast_nonneg _)) (Int.le_of_eq ?_))
  ac_rfl

#print axioms overall

#print axioms fromRaw
#print axioms coordinate
end LatticePost.Completion.Variance
