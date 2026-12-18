import SharedYield44

/-! Honest 44-mode jobs on actual 1,069-word tapes. Condition on
    a fixed challenge expansion table with no short entry. Mask failure
    is fatal. Unused tapes may also be required to have enough words. -/
namespace LatticePost.Completion.Mode44
open Sign44
open PointMass (total bit tuples scale monotone constant)
open ClassicalGame (score real scaleL ways)
open Stream (enough)
open Classical
noncomputable section
set_option maxHeartbeats 900000
set_option exponentiation.threshold 90000

def full (g : Expansion) := ∀ v, (g v).isSome = true
def good (i : Sign44.Profile) (x : RandomMask) := enough (maskWord i) 1024 x
def kept (i : Sign44.Profile) := total maskTapes.xs (fun x => bit (good i x))

theorem usable (i : Sign44.Profile) : kept i ≤ maskTapes.xs.length := by
  apply Nat.le_trans _ (Nat.le_of_eq (Nat.mul_one _))
  rw [← constant]
  apply monotone
  intro x; unfold bit; split <;> decide

theorem retained (i : Sign44.Profile) :
    maskTapes.xs.length * (2^416-1) ≤ kept i * 2^416 := by
  let miss := fun x : RandomMask => Stream.fails (maskWord i) 1024 x
  have tail : total maskTapes.xs miss * 2^416 ≤ maskTapes.xs.length := by
    rw [maskTapes.size]
    refine Stream.tailCount (Stream.miss (maskWord i)) 1473 (n := 1069) (k := 46)
      (bits := 416) (by decide) (maskCap i) (by decide +kernel) _ ?_ ?_
    · intro x; dsimp only [miss,Stream.fails]; split <;> decide
    · intro x h
      have t := Stream.accounting (maskWord i) (List.ofFn x)
      rw [List.length_ofFn] at t
      dsimp only [miss,Stream.fails,Stream.asList] at h
      split at h
      · omega
      · exact False.elim (h rfl)
  have partition : kept i + total maskTapes.xs miss = maskTapes.xs.length := by
    rw [kept,← PointMass.plus,← Nat.mul_one maskTapes.xs.length,← constant]
    apply congrArg (total maskTapes.xs)
    funext x
    simp only [bit,good,enough,miss,Stream.fails]
    split <;> split <;> omega
  omega

def finiteScore (a : Sign44.Matrix) (sk : Secrets) (g : Expansion) (m : Msg)
    (h : Oracle) (t : Nat) :=
  transcript h (fun req test => total maskTapes.xs (fun x => test (run a sk g req h x)))
    (job m t) t

def idealScore (a : Sign44.Matrix) (sk : Secrets) (f : Expand) (m : Msg)
    (h : Oracle) (t : Nat) :=
  score bundles.xs seeds.xs (real (honest a sk f)) (Job.stopOnRelease m t) t h

def pay (win retry : Nat) : Option Signature → Nat
  | some _ => win
  | none => retry

def coins := bundles.xs.length*seeds.xs.length

variable (a : Sign44.Matrix) (sk : Secrets) (g : Expansion) (m : Msg) (h : Oracle)

theorem idealStep (f : Expand) (t : Nat) :
    idealScore a sk f m h (t+1) = seeds.xs.length * total bundles.xs
      (fun d => pay (coins^t) (idealScore a sk f m h t) (lookup a sk f m h d)) := by
  rw [idealScore,Job.stopOnRelease,score,scaleL]
  apply congrArg (total bundles.xs)
  funext d
  rw [← constant]
  apply congrArg (total seeds.xs)
  funext v
  change score _ _ _ (if (lookup a sk f m h d).isSome then .stop true
    else Job.stopOnRelease m t) t h = _
  cases lookup a sk f m h d <;> rfl

theorem direct (filled : full g) (x : RandomMask) :
    run a sk g m h x = fromWords a sk (extend g) m h x := by
  unfold full at filled
  simp only [run,fromWords,report,filled,if_true]
  cases sampleWords m.idx x <;> rfl

theorem wordStep (filled : full g) (t : Nat) :
    finiteScore a sk g m h (t+1)*bundles.xs.length = kept m.idx * total bundles.xs
      (fun d => pay (maskTapes.xs.length^t) (finiteScore a sk g m h t)
        (lookup a sk (extend g) m h d)) := by
  let test : Result → Nat := fun o =>
    transcript h (fun req next => total maskTapes.xs (fun x => next (run a sk g req h x)))
      (match o with
       | none => .stop false
       | some none => job m t
       | some (some _) => .stop true) t
  rw [finiteScore,job,transcript]
  change total maskTapes.xs (fun x => test (run a sk g m h x))*_ = _
  simp only [direct a sk g m h filled]
  rw [finiteLaw,kept,scale]
  apply congrArg (total maskTapes.xs)
  funext x
  rw [scaleL]
  apply congrArg (total bundles.xs)
  funext d
  by_cases ok : enough (maskWord m.idx) 1024 x
  · rw [if_pos ok,bit,if_pos (show good m.idx x from ok),Nat.one_mul]
    cases lookup a sk (extend g) m h d <;> rfl
  · rw [if_neg ok,bit,if_neg (show ¬good m.idx x from ok),Nat.zero_mul]
    rfl

private theorem ordered {U L B V t I F : Nat} (fit : U ≤ L)
    (obs : Sign44.Bundle → Option Signature)
    (step : F*B = U*total bundles.xs (fun d => pay (L^t) I (obs d)))
    (z : Nat) (ih : U^t*z ≤ (B*V)^t*I) :
    U^(t+1)*(V*total bundles.xs (fun d => pay ((B*V)^t) z (obs d))) ≤ (B*V)^(t+1)*F := by
  have each (d) : U^t*pay ((B*V)^t) z (obs d) ≤ (B*V)^t*pay (L^t) I (obs d) := by
    cases obs d with
    | none => exact ih
    | some s =>
      rw [pay,pay,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit _)
  have h := monotone bundles.xs each
  rw [← scaleL,← scaleL] at h
  rw [Nat.pow_succ U,Nat.pow_succ (B*V)]
  have target := Nat.mul_le_mul_left (U*V) h
  refine Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans target (Nat.le_of_eq ?_))
  rw [show (B*V)^t*(B*V)*F = (B*V)^t*V*(F*B) by ac_rfl,step]
  ac_rfl

theorem wordJob (filled : full g) (t : Nat) :
    kept m.idx ^ t * idealScore a sk (extend g) m h t ≤ coins^t * finiteScore a sk g m h t := by
  induction t with
  | zero =>
    have e : idealScore a sk (extend g) m h 0 = 0 := by
      rw [idealScore,Job.stopOnRelease,score,if_neg (by decide)]
    rw [e,Nat.mul_zero]
    exact Nat.zero_le _
  | succ t ih =>
    rw [idealStep]
    exact ordered (B := bundles.xs.length) (V := seeds.xs.length) (t := t)
      (I := finiteScore a sk g m h t) (F := finiteScore a sk g m h (t+1)) (usable m.idx)
      (lookup a sk (extend g) m h) (wordStep a sk g m h filled t)
      (idealScore a sk (extend g) m h t) ih

#print axioms retained
#print axioms wordStep
#print axioms wordJob
end
end LatticePost.Completion.Mode44
