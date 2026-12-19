import HintChecks

/-! Both return codes and complete serialized suffixes. The input vectors
    can be any values in the contract, including rejected candidates. -/
namespace LatticePost.Reference.CSource.HintLoop
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

theorem mode44 {w : Nat} {lo z : Sign44.Vector} {r v : Sign44.Image}
    (ok : Inputs .small w lo z r v) (seed : Sign44.Seeds) :
    let result := finish .small w lo z r v
    match Reference.finish44 w lo z r v seed with
    | none => result = (false,List.replicate 2388 0)
    | some s => result.1 = true ∧ List.ofFn seed ++ result.2 = Sign44.packSig s := by
  have res : residualsOK .small r v = true ↔ ∀ i, guardAt 95232 78 44 (r i) (v i) := by
    rw [residualChecks]
    exact forall_congr' fun j => guards44 (ok.residual j)
  have edge : responsesOK .small w lo z = true ↔ edges 130993 w lo z := responseChecks ok
  have eq := finishEq .small w lo z r v
  dsimp only at eq
  rw [bits44 ok.residual] at eq
  have gate :
      ((responsesOK .small w lo z && residualsOK .small r v) = true ∧
        (PointMass.digits 1024).xs.countP (hints 95232 44 r v) ≤ 80) ↔
      edges 130993 w lo z ∧ postcheck 95232 78 44 80 r v := by
    rw [Bool.and_eq_true,edge,res,and_assoc]
    rfl
  rw [Reference.finish44,eq]
  by_cases valid : edges 130993 w lo z ∧ postcheck 95232 78 44 80 r v
  · rw [if_pos valid]
    have pack := Candidate.packed44 z (range ok (edge.mpr valid.1))
    rw [if_pos (by exact gate.mpr valid),pack]
    exact ⟨rfl,rfl⟩
  · rw [if_neg valid]
    rw [if_neg (by exact mt gate.mp valid)]
    rfl

theorem mode65 {w : Nat} {lo z : ClassicalGame.Vector} {r v : Residual .large}
    (ok : Inputs .large w lo z r v) (seed : Seeds) :
    let result := finish .large w lo z r v
    match Reference.Mode65.finish w lo z r v seed with
    | none => result = (false,List.replicate 3261 0)
    | some s => result.1 = true ∧ List.ofFn seed ++ result.2 = Wire.packSig s := by
  have res : residualsOK .large r v = true ↔ ∀ i, guardAt 261888 196 16 (r i) (v i) := by
    rw [residualChecks]
    exact forall_congr' fun j => guards65 (ok.residual j)
  have edge : responsesOK .large w lo z = true ↔ edges 524091 w lo z := responseChecks ok
  have eq := finishEq .large w lo z r v
  dsimp only at eq
  rw [bits65 ok.residual] at eq
  have gate :
      ((responsesOK .large w lo z && residualsOK .large r v) = true ∧
        (PointMass.digits 1536).xs.countP (hints 261888 16 r v) ≤ 55) ↔
      edges 524091 w lo z ∧ postcheck 261888 196 16 55 r v := by
    rw [Bool.and_eq_true,edge,res,and_assoc]
    rfl
  rw [Reference.Mode65.finish,eq]
  by_cases valid : edges 524091 w lo z ∧ postcheck 261888 196 16 55 r v
  · rw [if_pos valid]
    have pack := Candidate.packed65 z (range ok (edge.mpr valid.1))
    rw [if_pos (by exact gate.mpr valid),pack]
    exact ⟨rfl,rfl⟩
  · rw [if_neg valid]
    rw [if_neg (by exact mt gate.mp valid)]
    rfl

#print axioms mode44
#print axioms mode65
end LatticePost.Reference.CSource.HintLoop
