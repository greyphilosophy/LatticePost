import JointSpread

/-! A one-sided finite count inequality with an arbitrary nonnegative
    shift. The choice of shift at each profile is checked separately. -/
namespace LatticePost.Completion.Variance
open Fork.Ideal PointMass
open scoped Lean.Grind
variable {A : Type}
set_option maxHeartbeats 1200000

def centered (xs : List A) (f : A → Int) (b : Nat) (x : A) :=
  xs.length*(f x + b) - sumZ xs f

theorem shifted (xs : List A) (f : A → Int) (b : Nat) :
    sumZ xs (fun x => centered xs f b x * centered xs f b x) =
      xs.length*spread xs f + xs.length*xs.length*xs.length*((b:Int)*b) := by
  let n : Int := xs.length
  let a := n*b-sumZ xs f
  have each (x) : centered xs f b x * centered xs f b x =
      n*n*(f x*f x) + (2*n*a)*f x + a*a := by
    unfold centered a n; grind -cutsat
  simp only [each,addZ,mulZ,constZ,spread]
  unfold a n
  grind -cutsat

theorem oneSided (xs : List A) (f : A → Int) (M V C d b : Nat)
    (pos : 0 < xs.length) (apart : M+d ≤ C)
    (meanCap : sumZ xs f ≤ xs.length*(M:Int))
    (variance : spread xs f ≤ (xs.length:Int)*xs.length*V) :
    total xs (fun x => bit ((C : Int) ≤ f x)) * ((d+b)*(d+b)) ≤
      xs.length * (V+b*b) := by
  let n : Int := xs.length
  have np : 0 < n := Int.ofNat_lt.mpr pos
  have nn := Int.le_of_lt np
  let a := fun x => bit ((C : Int) ≤ f x)
  have point (x : A) : (n*n*((d+(b:Int))*(d+b)))*(a x : Int) ≤
      centered xs f b x * centered xs f b x := by
    unfold a bit
    split
    · rename_i hi
      have mb : (d:Int)+b+M ≤ f x + b := by omega
      have e := Int.mul_le_mul_of_nonneg_left mb nn
      rw [Int.mul_add n (d+(b:Int))] at e
      have bound : n*(d+(b:Int)) ≤ centered xs f b x := by
        unfold centered
        unfold n at *
        omega
      rw [Int.natCast_one,Int.mul_one,show n*n*((d+(b:Int))*(d+b)) = n*(d+(b:Int))*(n*(d+b)) by ac_rfl]
      exact Int.mul_self_le_mul_self
        (Int.mul_nonneg nn (Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))) bound
    · rw [Int.natCast_zero,Int.mul_zero]
      exact squarePos _
  have h := leZ xs point
  rw [mulZ,castZ,shifted] at h
  have bound := Int.le_trans h (Int.add_le_add_right (Int.mul_le_mul_of_nonneg_left variance nn) _)
  apply Int.ofNat_le.mp
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos np np)
  simp only [Int.natCast_add,Int.natCast_mul]
  unfold a n at *
  exact Int.le_trans (Int.le_of_eq (by ac_rfl))
    (Int.le_trans bound (Int.le_of_eq (by grind -cutsat)))

#print axioms shifted
#print axioms oneSided
end LatticePost.Completion.Variance
