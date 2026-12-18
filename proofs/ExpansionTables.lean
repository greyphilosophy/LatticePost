import ExpansionBound
import FiniteTable
import FiniteCompletion44

/-! Discard an entire index table on a single insufficient entry.
    Even arbitrary signs and shared table reuse respect this bound. -/
namespace LatticePost.Reference.Expansion
open PointMass Classical
open Stream (Byte)
noncomputable section
variable {X : Type} {a b : Nat}
abbrev Table (X : Type) := X → Tuple 248 256

def short (tau : Nat) (x : Tuple 248 256) := shortage tau (List.ofFn x)

theorem tableBound (domain : Space X a) (tables : Space (Table X) b)
    (tau den : Nat) (small : tau ≤ 256)
    (failed : Table X → Nat)
    (covers : ∀ t, failed t ≠ 0 → ∃ v, failed t ≤ short tau (t v))
    (rate : count 248 tau * (a*den) ≤ 256^248) :
    total tables.xs failed * den ≤ b := by
  apply Setup.risk domain tables (tuples 248 256) (by decide +kernel)
    (short tau) failed
  · intro t
    by_cases h : failed t = 0
    · rw [h]; exact Nat.zero_le _
    obtain ⟨v,hv⟩ := covers t h
    exact Nat.le_trans hv (termLe _ (fun j => short tau (t j)) (domain.all v))
  · rw [Nat.mul_comm a,Nat.mul_assoc]
    change number 248 tau * _ ≤ _
    rw [exactCount _ _ small,← countEq]
    exact rate

theorem entry44 (s : Sign44.Signs) (x : Sign44.Chunk) :
    Sign44.expand s x = none → short 39 x = 1 := by
  let t := Stream.prepend s (Stream.prepend x (fun _ => 0))
  have first : Stream.first 8 t = s := Stream.headBytes _ _
  have rest : (fun i : Fin 248 => t (8+i.val)) = x := by
    funext i
    simp [t,Stream.prepend,show ¬8+i.val < 8 by omega,i.isLt]
  have h := failureEq 39 217 rfl (by decide) t
  intro bad
  simp only [failure,BallArray.mode44,first,rest,bad,Option.map_none,Stream.indices,
    Option.isNone_none,if_true] at h
  exact h.symm

open Completion.Mode44 in
theorem all44 (tables : Space IndexTable b) (signs : SignsTable) :
    total tables.xs (fun t => Setup.indicator (¬completeTable signs t)) * 2^275 ≤ b := by
  apply tableBound Sign44.seeds tables 39 _ (by decide)
  · intro t h
    unfold Setup.indicator at *
    split at h
    · rename_i bad
      obtain ⟨v,hv⟩ := not_forall.mp bad
      refine ⟨v,?_⟩
      change ¬(Sign44.expand (signs v) (t v)).isSome = true at hv
      have miss : Sign44.expand (signs v) (t v) = none := by
        cases e : Sign44.expand (signs v) (t v) <;> simp_all only [Option.isSome_some,
          not_true_eq_false]
      rw [entry44 _ _ miss]
      split <;> decide
    · contradiction
  · rw [show 256^32*2^275 = (2^531:Nat) by decide +kernel]
    exact interval44.2

theorem entry65 (s : Stream.Tape) (x : Stream.Chunk)
    (idx : Stream.indices s 248 = List.ofFn x) (bad : (Stream.sample s 248).length ≠ 49) :
    short 49 x = 1 := by
  have h := failureEq 49 207 rfl (by decide) s
  have stop : BallArray.sample 49 207 s = none := by
    rw [BallArray.mode65]
    dsimp only [Ball.view]
    rw [if_neg bad]
  rw [failure,stop,idx] at h
  exact h.symm

theorem all65 (tables : Space (Table Seeds) b) (e : Stream.Aux) :
    total tables.xs (fun t => Setup.indicator (∃ v, Stream.bad (Stream.putIndices e t) v)) *
      2^41 ≤ b := by
  apply tableBound ClassicalGame.seeds tables 49 _ (by decide)
  · intro t h
    unfold Setup.indicator at *
    split at h
    · rename_i bad
      obtain ⟨v,hv⟩ := bad
      refine ⟨v,?_⟩
      rw [entry65 _ _ (Stream.sameIndices e t v) (of_decide_eq_true hv)]
      split <;> decide
    · contradiction
  · rw [show 256^48*2^41 = (2^425:Nat) by decide +kernel]
    exact interval65.2

#print axioms all44
#print axioms all65
end
end LatticePost.Reference.Expansion
