import WordLaw65
import SignerCount

/-! A fixed shared key and oracle across all attempts. An empty mask
    or a short expansion terminates the job. Only a normal rejection
    permits the next attempt. -/
namespace LatticePost.Completion.Mode65
open PointMass Transform ClassicalGame Classical
open Stream (enough RandomMask maskTapes maskWord)
open Wide (bundles honest)
open Reference
noncomputable section
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 90000

def full (g : Stream.Aux) := ∀ v, Stream.bad g v = false

def attempt (a : Matrix) (sk : Secrets) (g : Stream.Aux) (m : Wide.Msg)
    (h : Oracle) (x : RandomMask) : Signer.Event Signature :=
  (Reference.Mode65.offsets m.idx x).bind fun z =>
    let v := h (m.mu,ClassicalGame.encode (image a (draw m.lo z)))
    if Stream.bad g v then none else
      some (check (w := Wide.width m.idx) a sk (Stream.expansion g) m.lo z v)

def finiteScore (a : Matrix) (sk : Secrets) (g : Stream.Aux) (m : Wide.Msg)
    (h : Oracle) (t : Nat) :=
  Signer.score maskTapes.xs (fun _ => 0) Signer.released (attempt a sk g m h) t

def idealScore (a : Matrix) (sk : Secrets) (f : Expand) (m : Wide.Msg)
    (h : Oracle) (t : Nat) :=
  score bundles.xs seeds.xs (real (honest a sk f)) (Job.stopOnRelease m t) t h

def pay (win retry : Nat) : Option Signature → Nat
  | some _ => win
  | none => retry

def coins := bundles.xs.length*seeds.xs.length

variable (a : Matrix) (sk : Secrets) (g : Stream.Aux) (m : Wide.Msg) (h : Oracle)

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
    attempt a sk g m h x = fromWords a sk (Stream.expansion g) m h x := by
  unfold full at filled
  simp only [attempt,fromWords,filled,Bool.false_eq_true,if_false]
  cases Reference.Mode65.offsets m.idx x <;> rfl

theorem wordStep (filled : full g) (t : Nat) :
    finiteScore a sk g m h (t+1)*bundles.xs.length = kept m.idx * total bundles.xs
      (fun d => pay (maskTapes.xs.length^t) (finiteScore a sk g m h t)
        (lookup a sk (Stream.expansion g) m h d)) := by
  let test := fun o : Signer.Event Signature =>
    Signer.award Signer.released o * maskTapes.xs.length^t +
      Signer.retry o * finiteScore a sk g m h t
  have step : finiteScore a sk g m h (t+1) = total maskTapes.xs
      (fun x => test (fromWords a sk (Stream.expansion g) m h x)) := by
    rw [finiteScore,Signer.recurrence,scale,scale,← PointMass.plus]
    simp only [direct a sk g m h filled]
    rfl
  rw [step,finiteLaw,kept,scale]
  apply congrArg (total maskTapes.xs)
  funext x
  rw [scaleL]
  apply congrArg (total bundles.xs)
  funext d
  by_cases ok : enough (maskWord m.idx) 1280 x
  · rw [if_pos ok,bit,if_pos (show good m.idx x from ok),Nat.one_mul]
    cases lookup a sk (Stream.expansion g) m h d <;>
      simp [test,Signer.award,Signer.retry,Signer.released,pay]
  · rw [if_neg ok,bit,if_neg (show ¬good m.idx x from ok),Nat.zero_mul]
    simp [test,Signer.award,Signer.retry,Signer.released]

private theorem ordered {U L B V t I F : Nat} (fit : U ≤ L)
    (obs : Wide.Bundle → Option Signature)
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
    kept m.idx ^ t * idealScore a sk (Stream.expansion g) m h t ≤ coins^t * finiteScore a sk g m h t := by
  induction t with
  | zero =>
    have e : idealScore a sk (Stream.expansion g) m h 0 = 0 := by
      rw [idealScore,Job.stopOnRelease,score,if_neg (by decide)]
    rw [e,Nat.mul_zero]
    exact Nat.zero_le _
  | succ t ih =>
    rw [idealStep]
    exact ordered (B := bundles.xs.length) (V := seeds.xs.length) (t := t)
      (I := finiteScore a sk g m h t) (F := finiteScore a sk g m h (t+1)) (usable m.idx)
      (lookup a sk (Stream.expansion g) m h) (wordStep a sk g m h filled t)
      (idealScore a sk (Stream.expansion g) m h t) ih

#print axioms direct
#print axioms wordStep
#print axioms wordJob
end
end LatticePost.Completion.Mode65
