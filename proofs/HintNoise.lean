import RowVariance

/-! Conditional on a fixed adjustment vector, each hint depends on one
    independent residual cell. Subtract its exact count to center it. -/
namespace LatticePost.Completion.Variance
open Fork.Ideal PointMass
open scoped Lean.Grind
set_option maxHeartbeats 1500000
variable {N l : Nat}

def hits (f : Fin l → Nat) := total (letters l) f

def noise (i : Fin N) (f : Fin l → Nat) (x : Tuple N l) : Int :=
  (l:Int)*f (x i) - hits f

theorem meanNoise (i : Fin N) (f : Fin l → Nat) :
    sumZ (points N l) (noise i f) = 0 := by
  have h := congrArg Int.ofNat (uniformAt i f)
  simp only [Int.ofNat_eq_natCast,Int.natCast_mul] at h
  rw [show noise i f = (fun x => (l:Int)*f (x i) - hits f) from rfl,
      subZ,mulZ,castZ,constZ,h]
  exact Int.sub_self _

theorem energyNoise (i : Fin N) (f : Fin l → Nat) (binary : ∀ v, f v ≤ 1) :
    sumZ (points N l) (fun x => noise i f x * noise i f x) ≤
      (points N l).length*((l:Int)*hits f) := by
  let c : Int := hits f
  have bitSq (d : Fin l) : (f d : Int) * f d = f d := by
    have h := binary d
    rcases (show f d = 0 ∨ f d = 1 by omega) with e|e <;> simp [e]
  have eq (x : Tuple N l) : noise i f x * noise i f x =
      ((l:Int)-2*c)*((l:Int)*f (x i)) + c*c := by
    change ((l:Int)*f (x i)-c)*((l:Int)*f (x i)-c) = _
    have h := bitSq (x i)
    grind -cutsat
  have h : (l:Int)*(total (points N l) fun x => f (x i)) = (points N l).length*c := by
    rw [← Int.natCast_mul,uniformAt,Int.natCast_mul]; rfl
  simp only [eq,addZ,mulZ,castZ,constZ]
  rw [h]
  have extra := Int.mul_nonneg (Int.natCast_nonneg (points N l).length) (squarePos c)
  change _ ≤ (points N l).length*((l:Int)*c)
  grind

def allNoise (f : Fin N → Fin l → Nat) := aggregate (letters N) (fun i => noise i (f i))

theorem allMean (f : Fin N → Fin l → Nat) :
    sumZ (points N l) (allNoise f) = 0 := by
  unfold allNoise aggregate
  rw [swapZ]
  simp only [meanNoise,constZ,Int.mul_zero]

theorem separate (pos : 0 < l) (f : Fin N → Fin l → Nat) :
    spread (points N l) (allNoise f) ≤
      sumZ (letters N) (fun i => spread (points N l) (noise i (f i))) := by
  have h := readK (k := 1) pos (letters N) (fun i => noise i (f i))
    (fun j i => decide (i = j)) (by
      intro j
      rw [← List.countP_eq_length_filter]
      exact once _ _ (digits N).once (fun i k x y =>
        (of_decide_eq_true x).trans (of_decide_eq_true y).symm)) (by
      intro j i off x w
      have ne : i ≠ j := of_decide_eq_false off
      simp only [noise,replace,if_neg ne])
  simpa only [Int.natCast_one,Int.one_mul] using h

theorem totalEnergy (pos : 0 < l) (f : Fin N → Fin l → Nat)
    (binary : ∀ i v, f i v ≤ 1) (a : Fin N → Int)
    (small : ∀ i, (hits (f i) : Int) ≤ a i) :
    sumZ (points N l) (fun x => allNoise f x * allNoise f x) ≤
      (points N l).length*((l:Int)*sumZ (letters N) a) := by
  let xs := points N l
  have size : 0 < (xs.length : Int) := Int.ofNat_lt.mpr (by
    rw [show xs.length = l^N from (tuples N l).size]
    exact Nat.pow_pos pos)
  have coord (i : Fin N) : spread xs (noise i (f i)) ≤ xs.length *
      (xs.length * ((l:Int)*a i)) := by
    rw [spread,meanNoise,Int.mul_zero,Int.sub_zero]
    apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt size)
    exact Int.le_trans (energyNoise i (f i) (binary i))
      (Int.mul_le_mul_of_nonneg_left
        (Int.mul_le_mul_of_nonneg_left (small i) (Int.natCast_nonneg _)) (Int.le_of_lt size))
  have bound := Int.le_trans (separate pos f) (leZ (letters N) coord)
  rw [spread,allMean,Int.mul_zero,Int.sub_zero,mulZ,mulZ,mulZ] at bound
  exact Int.le_of_mul_le_mul_left bound size

#print axioms totalEnergy

#print axioms meanNoise
#print axioms energyNoise
#print axioms allMean
#print axioms separate
end LatticePost.Completion.Variance
