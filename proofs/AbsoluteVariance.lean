import SquareWords
import Adjustment

/-! Coordinate bounds before any assumption about overlap between
    different coefficients. These hold for every sign pattern. -/
namespace LatticePost.Completion
open scoped Lean.Grind
open PointMass
open ClassicalGame (Term action)
open Transform (Index)
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 90000

theorem signedSquare (bs : List Bool) :
    4*signed bs (fun z => (↑(z.natAbs*z.natAbs) : Int)) =
    8192^bs.length*((8191*(bs.length : Int)-2*shift bs)^2 + 22369621*bs.length) := by
  rw [signedEq,← cubeScaleN]
  have eq (s : Nat) :
      (4 : Int)*(((s : Int)-shift bs).natAbs*((s : Int)-shift bs).natAbs : Nat) =
        (-2*(shift bs : Int)+2*s)^2 := by
    rw [Int.natAbs_mul_self]
    grind -cutsat
  simp only [eq]
  rw [cubeSquare]
  grind -cutsat

theorem signedBound (bs : List Bool) :
    4*signed bs (fun z => (↑(z.natAbs*z.natAbs) : Int)) ≤
      ((bs.length : Int)^2+22369621*bs.length)*8192^bs.length := by
  let z : Int := 8191*(bs.length : Int)-2*shift bs
  obtain ⟨lo,hi⟩ := shiftBounds bs
  have fit : z.natAbs ≤ bs.length := by unfold z; omega
  have h := Nat.mul_le_mul fit fit
  have sq : z^2 ≤ (bs.length : Int)^2 := by
    have hg := Int.ofNat_le.mpr h
    rw [Int.natAbs_mul_self,Int.natCast_mul] at hg
    simpa only [show ∀ x : Int, x^2 = x*x from fun _ => by grind -cutsat] using hg
  rw [signedSquare,Int.mul_comm (8192^bs.length)]
  exact Int.mul_le_mul_of_nonneg_right (Int.add_le_add_right sq _)
    (Int.le_of_lt (Int.pow_pos (by decide)))

variable {N : Nat}

theorem magnitudeFloor (idx : Index → Fin N) (inj : ∀ a b, idx a = idx b → a = b)
    (j : Index) (ts : List Term) (nd : (ts.map Prod.fst).Nodup) (len : ts.length ≤ 49)
    (l : Nat) (bound : (l : Int)*8192^ts.length ≤ signed (ts.map (negative j)) magnitude) :
    8192^N*l ≤ total (tuples N 8192).xs (fun x => (adjusted idx j ts x).natAbs) := by
  have h := actionLaw idx inj j ts nd Int.natAbs
  have r := Int.mul_le_mul_of_nonneg_left bound
    (Int.le_of_lt (Int.pow_pos (by decide : (0:Int)<8192) (m := N)))
  unfold magnitude at r
  rw [← h] at r
  rw [show (8192:Int)^N * (l*8192^ts.length) =
    8192^ts.length*(8192^N*l) by ac_rfl] at r
  have h' := Int.le_of_mul_le_mul_left r (Int.pow_pos (by decide : (0:Int)<8192))
  simp only [adjustedEq idx j ts len]
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul,Int.natCast_pow]
  exact h'

theorem squareCap (idx : Index → Fin N) (inj : ∀ a b, idx a = idx b → a = b)
    (j : Index) (ts : List Term) (nd : (ts.map Prod.fst).Nodup) (len : ts.length ≤ 49) :
    4*total (tuples N 8192).xs (fun x =>
      (adjusted idx j ts x).natAbs*(adjusted idx j ts x).natAbs) ≤
      8192^N*(ts.length^2+22369621*ts.length) := by
  apply transfer idx inj j ts nd len (fun z => z.natAbs*z.natAbs)
  have h := signedBound (ts.map (negative j))
  rw [List.length_map] at h
  rw [Int.natCast_add,Int.natCast_pow,Int.natCast_mul]
  exact h

#print axioms signedBound
#print axioms magnitudeFloor
#print axioms squareCap
end LatticePost.Completion
