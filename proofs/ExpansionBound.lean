import ExpansionCount
import BallArray

/-! Exact finite shortage counts for the fixed 248-index scan.
    Signs and unused bytes can be arbitrary functions of the indices. -/
namespace LatticePost.Reference.Expansion
open Stream (Byte)
open PointMass (Tuple total tuples)

theorem distance (tau n : Nat) (room : n+tau = 256) (sign : Nat → Bool)
    (xs : List Byte) (st : Ball.State) (le : st.1 ≤ tau) :
    let done := xs.foldl (Ball.step tau n sign) st
    done.1 ≤ tau ∧ tau-done.1 = xs.foldl remaining (tau-st.1) := by
  induction xs generalizing st with
  | nil => exact ⟨le,rfl⟩
  | cons x xs ih =>
    have next : (Ball.step tau n sign st x).1 ≤ tau ∧
        tau - (Ball.step tau n sign st x).1 = remaining (tau-st.1) x := by
      simp only [Ball.step,remaining]
      rw [show 256-(tau-st.1) = n+st.1 by omega]
      by_cases hit : x.val ≤ n+st.1
      · by_cases done : st.1 < tau
        · simp [hit,done]; omega
        · simp [hit,done]; omega
      · simp [hit,le]
    rw [List.foldl_cons,List.foldl_cons,← next.2]
    exact ih _ next.1

def failure (tau n : Nat) (s : Stream.Tape) :=
  if (BallArray.sample tau n s).isNone then 1 else 0

theorem failureEq (tau n : Nat) (room : n+tau = 256) (bound : tau < 64) (s : Stream.Tape) :
    failure tau n s = shortage tau (Stream.indices s 248) := by
  have h := distance tau n room (Stream.sign s) (Stream.indices s 248) (Ball.view [])
    (Nat.zero_le _)
  dsimp only [Ball.view,List.length_nil,Nat.sub_zero] at h
  simp only [failure,BallArray.sampleEq room bound s (Stream.sign s) (fun _ _ => rfl),
    Ball.view,List.length_nil,shortage]
  split <;> simp only [Option.isNone_some,Option.isNone_none,Bool.false_eq_true,
    if_true,if_false] <;> split <;> omega

abbrev Feed := Tuple 248 256 → Stream.Tape

def feeds (s : Feed) := ∀ x, Stream.indices (s x) 248 = List.ofFn x

def failures (tau n : Nat) (s : Feed) :=
  total (tuples 248 256).xs (fun x => failure tau n (s x))

theorem failuresEq (tau n : Nat) (room : n+tau = 256) (bound : tau < 64)
    (s : Feed) (given : feeds s) : failures tau n s = count 248 tau := by
  unfold feeds at given
  simp only [failures,failureEq tau n room bound,given,countEq]
  exact exactCount 248 tau (by omega)

theorem mode44 (s : Feed) (given : feeds s) :
    (256^248 : Nat) < failures 39 217 s * 2^532 ∧ failures 39 217 s * 2^531 ≤ 256^248 := by
  rw [failuresEq 39 217 rfl (by decide) s given]
  exact interval44

theorem mode65 (s : Feed) (given : feeds s) :
    (256^248 : Nat) < failures 49 207 s * 2^426 ∧ failures 49 207 s * 2^425 ≤ 256^248 := by
  rw [failuresEq 49 207 rfl (by decide) s given]
  exact interval65

def supply (s : Stream.Tape) : Feed := fun x j =>
  if ok : 8 ≤ j ∧ j < 256 then x ⟨j-8,by omega⟩ else s j

theorem supplied (s : Stream.Tape) : feeds (supply s) := by
  intro x
  unfold Stream.indices
  apply congrArg List.ofFn
  funext i
  rw [supply,dif_pos (by omega)]
  exact congrArg x (Fin.ext (by simp only; omega))

#print axioms supplied

#print axioms failureEq
#print axioms mode44
#print axioms mode65
end LatticePost.Reference.Expansion
