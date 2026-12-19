import MagnitudeLower

/-! Second moment of signed uniform words. Doubling clears the
    half-integer center. All sums and powers are exact integers. -/
namespace LatticePost.Completion
open scoped Lean.Grind
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 80000

theorem digitSquares (n : Nat) (a : Int) :
    3 * sumN (fun i => (a + 2*i)^2) n =
      3*n*a^2 + 6*a*n*(n-1 : Int) + 2*n*(n-1 : Int)*(2*n-1 : Int) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [sumN,Int.mul_add,ih,Int.natCast_add,Int.natCast_one]
    grind -cutsat

theorem singleSquare (a : Int) :
    sumN (fun i => (a+2*i)^2) 8192 = 8192*((a+8191)^2+22369621) := by
  have h := digitSquares 8192 a
  rw [show ((8192 : Nat) : Int) = 8192 by rfl] at h
  have eq : 3*(8192*((a+8191)^2+22369621)) =
      3*8192*a^2+6*a*8192*(8192-1)+2*8192*(8192-1)*(2*8192-1) := by grind -cutsat
  exact Int.eq_of_mul_eq_mul_left (by decide : (3 : Int) ≠ 0) (h.trans eq.symm)

theorem sumScaleN (c : Int) (f : Nat → Int) (n : Nat) :
    sumN (fun k => c*f k) n = c*sumN f n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,sumN,ih,Int.mul_add]

theorem cubeScaleN (t : Nat) (c : Int) (f : Nat → Int) :
    cube t (fun k => c*f k) = c*cube t f := by
  unfold cube
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [cubeN,cubeN]
    simp only [sumScaleN,ih]

theorem cubeSquare (t : Nat) (a : Int) :
    cube t (fun s => (a+2*s)^2) = 8192^t*((a+8191*t)^2 + 22369621*t) := by
  induction t generalizing a with
  | zero => simp [cube,cubeN]
  | succ t ih =>
    have digit (s : Nat) : sumN (fun i => (a+2*((s+i : Nat) : Int))^2) 8192 =
        8192*(((a+8191)+2*s)^2 + 22369621) := by
      simp only [Int.natCast_add,Int.mul_add,← Int.add_assoc]
      rw [singleSquare]
      grind -cutsat
    rw [cube,cubeN]
    simp only [digit]
    rw [← cube,cubeScaleN,cube,cubeAdd,cubeConstant,← cube,ih]
    rw [Int.pow_succ,Int.natCast_add,Int.natCast_one,show ((8192:Nat):Int) = 8192 by rfl]
    grind -cutsat

#print axioms digitSquares
#print axioms cubeSquare
end LatticePost.Completion
