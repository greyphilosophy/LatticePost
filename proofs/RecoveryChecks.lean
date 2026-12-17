import Theorem2

/-! Boundary checks for the public win event and the two game populations. -/
namespace LatticePost.Recovery
open ClassicalGame PointMass Transform Bounds
noncomputable section
set_option exponentiation.threshold 30000

namespace Checks

/-- A nonempty adaptive game. The strategy can condition its answer on
    both the oracle response and the public result of a signing call. -/
def adaptive (f : Expand) (x : Input) (m : Seeds → Request)
    (k : Seeds → Nat → Option Signature → Option Candidate) : Game 1 1 where
  challenge := f
  strategy _ _ := .query x fun v => .request (m v) fun n o => .finish (k v n o)
  budget _ _ := by
    rw [judge,Within]
    refine ⟨by decide,fun v => ?_⟩
    rw [judge,Within]
    exact ⟨by decide, fun _ _ => True.intro⟩

theorem oneOfEach (f : Expand) (x : Input) (m : Seeds → Request)
    (k : Seeds → Nat → Option Signature → Option Candidate) :
    let gs := [adaptive f x m k]
    claimed (total gs honestCount * 8380417^1536 - (advantage gs + trials gs * 9^2816))
      (trials gs * 8380417^1536) 264192 :=
  classicalKeyRecovery [adaptive f x m k] (Nat.zero_lt_succ 0)

/-- Test every fixed matrix and every short candidate against a constant
    error, including an offset of -4 represented by q-4. -/
def shifted (a : Matrix) (s : Candidate) (d : Int) : Relation :=
  flattenRelation fun r i => mat a (pack s) r i + d

theorem errorTest (a : Matrix) (s : Candidate) (hs : ∀ c, Small (s c)) (d : Int) :
    accepts a (shifted a s d) (some s) = true ↔ -4 ≤ center d ∧ center d ≤ 4 := by
  have e (r : Row) (i : Index) : noise a (shifted a s d) s r i = center d := by
    unfold noise shifted
    rw [fullFlat]
    unfold center
    omega
  rw [accepts,decide_eq_true_eq]
  constructor
  · intro h
    simpa only [e] using h.2 0 0
  · intro h
    exact ⟨hs, fun r i => by rw [e]; exact h⟩

theorem endpoints (a : Matrix) (s : Candidate) (hs : ∀ c, Small (s c)) :
    accepts a (shifted a s 8380413) (some s) = true ∧
    accepts a (shifted a s 4) (some s) = true ∧
    accepts a (shifted a s 8380412) (some s) = false ∧
    accepts a (shifted a s 5) (some s) = false := by
  simp only [← Bool.not_eq_true,errorTest a s hs]
  decide +kernel

/-- Zero error cannot rescue an out-of-range candidate. -/
theorem outOfRange (a : Matrix) (s : Candidate) (c : Column) (i : Index)
    (h : s c i < -4 ∨ 4 < s c i) :
    accepts a (shifted a s 0) (some s) = false := by
  rw [accepts,decide_eq_false_iff_not]
  intro v
  have := v.1 c i
  omega

/-- With no signing calls, the real and simulated counts agree exactly
    even with a nonzero budget of adaptive hash queries. -/
theorem noSigning {qH : Nat} (gs : List (Game qH 0)) (pos : 0 < gs.length) :
    total gs honestCount = total gs structuredCount := by
  have h := numericalCorollary (simulation gs pos)
  rw [Nat.mul_zero,charge,Nat.zero_mul,Nat.mul_zero] at h
  have z := Nat.eq_zero_of_le_zero h
  have g := (Nat.mul_eq_zero.mp z).resolve_right (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  unfold gap at g
  omega

#print axioms oneOfEach
#print axioms endpoints
#print axioms outOfRange
#print axioms noSigning

end Checks

end
end LatticePost.Recovery
