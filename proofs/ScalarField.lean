import ScalarSource
import Sign44

/-! Correctness of the extracted arithmetic on canonical inputs and the
    documented signed reduction interval. -/
namespace LatticePost.Reference.CSource
open CValue

theorem conditionalSub (a : Nat) (bound : a < 3 * 8380417) :
    subtract_q a = if a < 8380417 then a else a - 8380417 := by
  unfold subtract_q
  dsimp only
  rw [Nat.shiftRight_eq_div_pow]
  split
  · have bit : sub32 a 8380417 / 2^31 = 1 := by unfold sub32; omega
    rw [bit, show (sub32 0 1 &&& 8380417) = 8380417 by decide]
    unfold add32 sub32
    omega
  · have bit : sub32 a 8380417 / 2^31 = 0 := by unfold sub32; omega
    rw [bit, show (sub32 0 0 &&& 8380417) = 0 by decide]
    unfold add32 sub32
    omega

theorem reduceEq (x : Int) (lo : -8380417 ≤ x) (hi : x < 2*8380417) :
    0 ≤ x + 8380417 ∧ x + 8380417 < 2147483648 ∧
    (reduce x : Int) = x % 8380417 := by
  refine ⟨by omega, by omega, ?_⟩
  have e := castExact (x := x + 8380417) (by omega)
  unfold reduce
  rw [conditionalSub _ (by rw [conditionalSub _ (by omega)]; split <;> omega),
    conditionalSub _ (by omega)]
  split
  · omega
  · split <;> omega

theorem centerEq (a : Nat) (ha : a < 8380417) :
    center a = PointMass.center a ∧ -4190208 ≤ center a ∧ center a ≤ 4190208 := by
  have same : Int.ofNat a = (a : Int) := rfl
  unfold center PointMass.center flag
  rw [same]
  simp only [show u32 (Int.tdiv 8380417 2) = 4190208 by decide, decide_eq_true_eq]
  split <;> omega

theorem mulEq (a b : Nat) (ha : a < 8380417) (hb : b < 8380417) :
    a*b < 2^46 ∧ mul a b = (a*b) % 8380417 := by
  have e : a*b < 8380417 * 8380417 :=
    Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (by decide)
  refine ⟨by omega, ?_⟩
  unfold mul narrow mul64
  rw [Nat.mod_eq_of_lt (by omega : a*b < 18446744073709551616)]
  omega

theorem high44 (a : Nat) (ha : a < 8380417) :
    (Mode44.high a : Int) = Sign44.high a := by
  unfold Mode44.high Sign44.high sub32 add32
  omega

theorem high65 (a : Nat) (ha : a < 8380417) :
    (Mode65.high a : Int) = LatticePost.high a := by
  unfold Mode65.high LatticePost.high sub32 add32
  omega

#print axioms conditionalSub
#print axioms reduceEq
#print axioms centerEq
#print axioms mulEq
#print axioms high44
#print axioms high65
end LatticePost.Reference.CSource
