import HintMargin

/-! Apply the two-loss estimate to the honest postcheck in both modes.
    All upper labels and the valid sparse challenge may be fixed. -/
namespace LatticePost.Completion.Variance
open PointMass Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 100000

variable {N m l : Nat}

theorem strongPost (step mid : Int) (hi : Int → Int) (labels : Tuple N m)
    (γ h M P V d b pct : Nat)
    (law : ∀ (a : Fin m) (d : Fin l), hi (cell step mid a d) = a.val)
    (hints : ∀ (a : Fin m) (v : Int),
      total (digits l).xs (changes step mid hi a v) ≤ v.natAbs)
    (v : Tuple N 8192 → Fin N → Int)
    (stats : ∀ i, estimates (tuples N 8192).xs (fun x => v x i) γ M P)
    (variance : spread (points N 8192) (absTotal v) ≤
      (points N 8192).length*(points N 8192).length*(V:Int))
    (pos : 0 < l) (gap : N*M+d ≤ l*h) (room : 0 < (d+b)*(d+b))
    (margin : 1000*((V+l*(N*M)+b*b)*10^11+N*P*((d+b)*(d+b)))+
        pct*((d+b)*(d+b))*10^11 ≤ 1000*((d+b)*(d+b))*10^11)
    (passes : (Fin N → Int) → (Fin N → Int) → Prop)
    (ok : ∀ (d : Tuple N l) (z : Fin N → Int),
      (∀ i, -(γ : Int) < z i ∧ z i < γ) →
      (digits N).xs.countP (fun i => decide
        (hi (residualCell step mid labels d i + z i) ≠ hi (residualCell step mid labels d i))) < h →
      passes (residualCell step mid labels d) z) :
    pct * (restricted N l).xs.length ≤ 1000 * total (restricted N l).xs
      (fun p => bit (passes (residualCell step mid labels p.2) (v p.1))) := by
  let f := fun x i => changes (l := l) step mid hi (labels i) (v x i)
  refine allowance v f _ γ h M P V d b pct pos gap room margin ?_ ?_ stats variance ?_
  · intro x i y
    unfold f changes bit
    split <;> decide
  · intro x i
    exact hints (labels i) (v x i)
  · intro p small hint
    apply ok _ _ small
    rw [hintWeight]
    simp only [residualCell,law]
    exact hint

theorem strong44 (a : Tuple 1024 1023) (labels : Tuple 1024 44) (c : Sign44.Challenge)
    (nd : (c.val.map Prod.fst).Nodup) :
    670 * (restricted 1024 190307).xs.length ≤
    1000 * total (restricted 1024 190307).xs (fun p =>
      bit (Sign44.passes (residualCell 190464 95153 labels p.2) (Sign44.adjust (column44 a p.1) c))) := by
  refine strongPost 190464 95153 Sign44.high labels 95232 81 11799 1 (39*1024*79359344) 3332691 1640901 670
    (fun h d => (cell44 h d).1) hints44 (fun x => Sign44.adjust (column44 a x) c)
    (stats44 a c nd) (variance44 a c nd)
    (by decide) (by decide) (by decide) (by decide) Sign44.passes ?_
  intro d z small hint
  refine ⟨?_,small,Nat.le_of_lt_succ hint⟩
  intro i
  rw [residualCell,(cell44 (labels i) (d i)).2]
  omega

theorem strong65 (a : Tuple 1536 1023) (labels : Tuple 1536 16) (c : ClassicalGame.Challenge)
    (nd : (c.val.map Prod.fst).Nodup) :
    816 * (restricted 1536 523383).xs.length ≤
    1000 * total (restricted 1536 523383).xs (fun p =>
      bit (ClassicalGame.passes (residualCell 523776 261691 labels p.2)
        (ClassicalGame.adjust (column65 a p.1) c))) := by
  refine strongPost 523776 261691 high labels 261888 56 13222 0 (49*1536*99867649) 9000456 2016100 816
    (fun h d => (cell65 h d).1) hints65 (fun x => ClassicalGame.adjust (column65 a x) c)
    (stats65 a c nd) (variance65 a c nd)
    (by decide) (by decide) (by decide) (by decide) ClassicalGame.passes ?_
  intro d z small hint
  refine ⟨?_,small,Nat.le_of_lt_succ hint⟩
  intro i
  rw [residualCell,(cell65 (labels i) (d i)).2]
  omega

#print axioms strongPost
#print axioms strong44
#print axioms strong65
end
end LatticePost.Completion.Variance
