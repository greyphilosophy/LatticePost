import ByteCounts
import FiniteCompletion44

/-! Mode 44 uses a transcript in its lower estimate. Relate that
    transcript to the sequential signer without assuming a full table. -/
namespace LatticePost.Completion.Mode44
open PointMass (total scale tuples)
open Sign44
open Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 90000

def indicesSource (signs : SignsTable) (e : IndexTable) : Wire.Source := fun arg i =>
  let v : Sign44.Seeds := fun j => (arg.2[j.val]?).getD 0
  if hi : i < 8 then signs v ⟨i,hi⟩
  else if bound : i < 256 then e v ⟨i-8,by omega⟩ else 0

theorem indicesLaw (signs : SignsTable) (e : IndexTable) :
    ball (indicesSource signs e) = boundedExpansion signs e := by
  funext v
  have same : (fun j : Fin 32 => ((List.ofFn v)[j.val]?).getD 0) = v := by
    funext j
    rw [List.getElem?_ofFn,dif_pos j.isLt]
    rfl
  have sign : Stream.first 8 (indicesSource signs e (false,List.ofFn v)) = signs v := by
    funext i
    simp only [Stream.first,indicesSource,same,dif_pos i.isLt]
  have indices : (fun i : Fin 248 => indicesSource signs e (false,List.ofFn v) (8+i.val)) =
      e v := by
    funext i
    simp only [indicesSource,same,dif_neg (show ¬8+i.val < 8 by omega),
      dif_pos (show 8+i.val < 256 by omega)]
    exact congrArg (e v) (Fin.ext (by dsimp; omega))
  rw [ball,boundedExpansion]
  rw [sign,indices]

theorem transcriptLaw (a : Sign44.Matrix) (sk : Secrets) (g : Expansion)
    (m : Msg) (h : Oracle) (t : Nat) :
    finiteScore a sk g m h t = Reference.Signer.score maskTapes.xs
      (fun _ => 0) Reference.Signer.released (run a sk g m h) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [finiteScore,job,transcript,Reference.Signer.recurrence,← ih,scale,scale,← PointMass.plus]
    apply congrArg (total maskTapes.xs)
    funext x
    cases z : run a sk g m h x with
    | none => simp [transcript,Reference.Signer.award,Reference.Signer.retry,Reference.Signer.released]
    | some s =>
      cases s <;> simp [transcript,Reference.Signer.award,Reference.Signer.retry,
        Reference.Signer.released,finiteScore]

#print axioms indicesLaw
#print axioms transcriptLaw
end
end LatticePost.Completion.Mode44
