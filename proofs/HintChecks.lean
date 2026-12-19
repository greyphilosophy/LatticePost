import HintSuffix

/-! Connect the two groups of strict checks and the unmasked hint bits
    to the reference finish conditions for all inputs in the C contract. -/
namespace LatticePost.Reference.CSource.HintLoop
open Recovery (Mode layout)
open Candidate (Vector)

structure Inputs (m : Mode) (w : Nat) (lo z : Vector m) (r v : Residual m) : Prop where
  width : 1 ≤ w ∧ (w : Int) ≤ Candidate.limit m
  left : ∀ j, -8380417 ≤ lo j ∧ lo j ≤ 8380417
  raw : ∀ j, -2*8380417 ≤ z j ∧ z j ≤ 2*8380417
  residual : ∀ j, admissible (r j) (v j)

theorem everyResponse (m : Mode) (w : Nat) (lo z : Vector m) :
    responsesOK m w lo z = true ↔
      ∀ i, Candidate.guards m (z i) (lo i) w = (false,false) := by
  simp only [responsesOK,Bool.not_eq_true',Candidate.noFailure,true_and,Candidate.failures]
  constructor
  · intro allFlags i
    let g := Candidate.guards m (z i) (lo i) w
    have each : ∀ b ∈ [g.1,g.2], b = false := by
      intro b mem
      exact allFlags b (List.mem_flatMap.mpr ⟨g,List.mem_ofFn.mpr ⟨i,rfl⟩,mem⟩)
    exact Prod.ext (each g.1 (by simp)) (each g.2 (by simp))
  · intro allChecks b mem
    obtain ⟨g,hg,hb⟩ := List.mem_flatMap.mp mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    simpa [allChecks] using hb

theorem responseChecks {m : Mode} {w : Nat} {lo z : Vector m} {r v : Residual m}
    (ok : Inputs m w lo z r v) :
    responsesOK m w lo z = true ↔ edges (Candidate.limit m) w lo z := by
  rw [everyResponse]
  apply forall_congr'
  intro j
  have ww := ok.width
  cases m <;> simp [Candidate.limit] at ww <;>
    simp [Candidate.guards,Candidate.Source.check44,Candidate.Source.check65,Candidate.limit,
      response,Reference.u32,CValue.u32,CValue.mul32] <;> omega

theorem range {m : Mode} {w : Nat} {lo z : Vector m} {r v : Residual m}
    (ok : Inputs m w lo z r v) (pass : responsesOK m w lo z = true)
    (j : Fin (layout m).count) :
    -Candidate.limit m ≤ z j ∧ z j ≤ Candidate.limit m := by
  have width : 1 ≤ w ∧ w ≤ 524091 := by
    have := ok.width
    cases m <;> simp [Candidate.limit] at this <;> omega
  exact ((Candidate.guardLaw m (z j) (lo j) w (ok.raw j) (ok.left j) width).mp
    ((everyResponse m w lo z).mp pass j)).2

theorem bits44 {r v : Residual .small} (ok : ∀ i, admissible (r i) (v i)) :
    markedBits .small r v = hints 95232 44 r v := by
  funext j
  simp only [markedBits,evaluate,decision44 (ok j),hints]
  cases hinted 95232 44 (r j) (v j) <;> rfl

theorem bits65 {r v : Residual .large} (ok : ∀ i, admissible (r i) (v i)) :
    markedBits .large r v = hints 261888 16 r v := by
  funext j
  simp only [markedBits,evaluate,decision65 (ok j),hints]
  cases hinted 261888 16 (r j) (v j) <;> rfl

theorem residualChecks (m : Mode) (r v : Residual m) :
    residualsOK m r v = true ↔ ∀ j, accepted (evaluate m (r j) (v j)) = true := by
  simp [residualsOK,List.all_eq_true,List.mem_ofFn]

#print axioms responseChecks
#print axioms range
#print axioms bits44
#print axioms bits65
#print axioms residualChecks
end LatticePost.Reference.CSource.HintLoop
