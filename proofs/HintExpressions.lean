import HintSource
import ScalarField
import HintFinish

/-! The decision and both strict guards on actual residual inputs.
    The signed and unsigned input ranges are those in checks.h.acsl. -/
namespace LatticePost.Reference.CSource.HintLoop
open CValue

theorem bitEq (b : Bool) : CValue.u32 (flag b) = b.toNat := by cases b <;> rfl

theorem inputs {r v : Int} (ok : admissible r v) :
    (CSource.reduce r : Int) = r % 8380417 ∧
    CSource.reduce r < 8380417 ∧
    (CSource.reduce ((CSource.reduce r : Int) + v) : Int) = (r+v) % 8380417 ∧
    CSource.reduce ((CSource.reduce r : Int) + v) < 8380417 := by
  obtain ⟨lo,hi,vl,vh⟩ := ok
  have a := (CSource.reduceEq r lo hi).2.2
  have b := (CSource.reduceEq ((CSource.reduce r : Int)+v) (by omega) (by omega)).2.2
  exact ⟨a,by omega,by omega,by omega⟩

private theorem compareHigh {a b : Nat} {x y : Int}
    (ha : (a : Int) = x) (hb : (b : Int) = y) :
    decide (a ≠ b) = decide (x ≠ y) := by
  simp [← ha,← hb]; omega

theorem decision44 {r v : Int} (ok : admissible r v) :
    (evaluate44 r v).1 = (hinted 95232 44 r v).toNat := by
  obtain ⟨a,aa,b,bb⟩ := inputs ok
  rw [Reference.hint44 ok]
  simp only [evaluate44,bitEq,Int.ofNat_eq_coe]
  apply congrArg Bool.toNat
  apply compareHigh
  · rw [CSource.high44 _ bb,b,Sign44.high,Sign44.high,Int.emod_emod]
  · rw [CSource.high44 _ aa,a,Sign44.high,Sign44.high,Int.emod_emod]

theorem decision65 {r v : Int} (ok : admissible r v) :
    (evaluate65 r v).1 = (hinted 261888 16 r v).toNat := by
  obtain ⟨a,aa,b,bb⟩ := inputs ok
  rw [Reference.hint65 ok]
  simp only [evaluate65,bitEq,Int.ofNat_eq_coe]
  apply congrArg Bool.toNat
  apply compareHigh
  · rw [CSource.high65 _ bb,b,high,high,Int.emod_emod]
  · rw [CSource.high65 _ aa,a,high,high,Int.emod_emod]

def accepted (ev : Nat × Bool × Bool) := !(ev.2.1 || ev.2.2)

theorem guards44 {r v : Int} (ok : admissible r v) :
    accepted (evaluate44 r v) = true ↔ guardAt 95232 78 44 r v := by
  have a := (inputs ok).1
  have hi := CSource.high44 _ (inputs ok).2.1
  have bound : Mode44.high (CSource.reduce r) < 44 := Nat.mod_lt _ (by decide)
  rw [a,Sign44.high,Int.emod_emod] at hi
  have low : (CSource.reduce r : Int) - (mul32 (Mode44.high (CSource.reduce r)) 190464 : Int) =
      r % 8380417 - 190464 * Sign44.high r := by
    unfold mul32 Sign44.high
    omega
  rw [Reference.guard44 ok]
  simp only [accepted,evaluate44,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not,
    show Int.tdiv 8380417 2 = 4190208 by decide,Int.ofNat_eq_coe,low]
  have hb : 0 ≤ Sign44.high r ∧ Sign44.high r < 44 := by unfold Sign44.high; omega
  unfold Sign44.lowPart CValue.u32 sub32 mul32 flag
  obtain ⟨_,_,vl,vh⟩ := ok
  simp only [decide_eq_true_eq]
  split <;> omega

theorem guards65 {r v : Int} (ok : admissible r v) :
    accepted (evaluate65 r v) = true ↔ guardAt 261888 196 16 r v := by
  have a := (inputs ok).1
  have hi := CSource.high65 _ (inputs ok).2.1
  have bound : Mode65.high (CSource.reduce r) < 16 := Nat.mod_lt _ (by decide)
  rw [a,high,Int.emod_emod] at hi
  have low : (CSource.reduce r : Int) - (mul32 (Mode65.high (CSource.reduce r)) 523776 : Int) =
      r % 8380417 - 523776 * high r := by
    unfold mul32 high
    omega
  rw [Reference.guard65 ok]
  simp only [accepted,evaluate65,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not,
    show Int.tdiv 8380417 2 = 4190208 by decide,Int.ofNat_eq_coe,low]
  have hb : 0 ≤ high r ∧ high r < 16 := by unfold high; omega
  unfold lowPart CValue.u32 sub32 mul32 flag
  obtain ⟨_,_,vl,vh⟩ := ok
  simp only [decide_eq_true_eq]
  split <;> omega

#print axioms decision44
#print axioms decision65
#print axioms guards44
#print axioms guards65
end LatticePost.Reference.CSource.HintLoop
