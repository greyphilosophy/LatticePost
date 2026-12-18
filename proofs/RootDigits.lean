import TwoPivots

/-! Fix all but two coefficients of a short polynomial, or all but
    the constant coefficient of a response polynomial. -/
namespace LatticePost.Completion
open PointMass Transform
open ClassicalGame (Signed spectrum liftPoly)
open Reference.Ball (oneAt unitTransform)
open scoped Lean.Grind
noncomputable section
set_option maxHeartbeats 800000

private theorem scaleEval {n : Nat} (f : Fin n → F) (a t : F) :
    eval (List.ofFn fun i => a*f i) t = a*eval (List.ofFn f) t := by
  induction n with
  | zero => simp only [List.ofFn_zero,eval]; grind -cutsat
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ (f := f),eval,eval,ih (fun i => f i.succ)]
    grind -cutsat

theorem scaleSpike (i j : Index) (a : F) :
    transform (fun k => a*oneAt i k) j = a*(root j)^i.val := by
  rw [← unitTransform]
  exact scaleEval (oneAt i) a (root j)

theorem twoEffects (x y : Signed) (j : Index)
    (eq : spectrum x j = spectrum y j)
    (rest : ∀ i : Index, i ≠ 0 → i ≠ 128 → x i = y i) :
    residue (x 0) + root j ^ 128 * residue (x 128) =
    residue (y 0) + root j ^ 128 * residue (y 128) := by
  let p := residue (x 0) - residue (y 0)
  let q := residue (y 128) - residue (x 128)
  have split : (fun i => liftPoly x i - liftPoly y i) =
      fun i => p*oneAt 0 i - q*oneAt 128 i := by
    funext i
    by_cases a : i = 0
    · subst i
      simp only [oneAt,liftPoly,if_true,if_neg (by decide : (128 : Index) ≠ 0),p]
      grind -cutsat
    by_cases b : i = 128
    · subst i
      simp only [oneAt,liftPoly,if_true,if_neg (by decide : (0 : Index) ≠ 128),q]
      grind -cutsat
    simp only [oneAt,liftPoly,if_neg (Ne.symm a),if_neg (Ne.symm b),rest i a b]
    grind -cutsat
  have e := transformSub (liftPoly x) (liftPoly y) j
  rw [split,transformSub (fun i => p*oneAt 0 i) (fun i => q*oneAt 128 i),
    scaleSpike,scaleSpike] at e
  change p*(1 : F)-q*root j^128 = spectrum x j - spectrum y j at e
  rw [eq] at e
  unfold p q at e
  generalize root j^128 = r at e ⊢
  grind -cutsat

theorem shortRecovery (x y : Signed) (j : Index)
    (hx : ∀ i, -4 ≤ x i ∧ x i ≤ 4) (hy : ∀ i, -4 ≤ y i ∧ y i ≤ 4)
    (eq : spectrum x j = spectrum y j) (rest : ∀ i : Index, i ≠ 0 → i ≠ 128 → x i = y i) :
    x = y := by
  have h := shortUnique j _ _ _ _ (hx 0) (hx 128) (hy 0) (hy 128) (twoEffects x y j eq rest)
  funext i
  by_cases a : i = 0
  · subst i; exact h.1
  by_cases b : i = 128
  · subst i; exact h.2
  exact rest i a b

theorem boxRecovery (x y : Signed) (j : Index) (eq : spectrum x j = spectrum y j)
    (rest : ∀ i : Index, i ≠ 0 → x i = y i)
    (bound : -8380417 < x 0-y 0 ∧ x 0-y 0 < 8380417) : x = y := by
  have h := twoEffects x y j eq (fun i a _ => rest i a)
  rw [rest 128 (by decide)] at h
  have same : residue (x 0) = residue (y 0) := by grind -cutsat
  have e := ClassicalGame.residueSame same
  funext i
  by_cases a : i = 0
  · subst i; omega
  exact rest i a

#print axioms shortRecovery
#print axioms boxRecovery
end
end LatticePost.Completion
