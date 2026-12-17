import PublicReader

/-! Retain the actual output pair and score it with the ordinary
    verifier. Discard every previously requested digest, even when the
    corresponding signing request failed. The collision game already
    covers every forgery so discarded. -/
namespace LatticePost.Ordinary
open Classical PointMass ClassicalGame Transform Bounds Forgery
noncomputable section
set_option exponentiation.threshold 42000

open ClassicalStep
attribute [local irreducible] decode

def emit (d : DigestFn) (past : List Frame) (s : Signature) : Option Frame → Output
  | none => none
  | some m => if matching d past (d m) = none then some (m,s) else none

private def retry (msg : Request) (k : Nat → Option Signature → Script) : Nat → Nat → Script
  | 0, used => k used none
  | n+1, used => .trial msg fun
    | none => retry msg k n (used+1)
    | some s => k (used+1) (some s)

def compile (d : DigestFn) : List Frame → Search → Script
  | _, .stop => .stop none
  | past, .submit o => .stop (emit d past o.2 (decode o.1 o.2.2.1))
  | past, .query x k => .ask x fun v => compile d past (k v)
  | past, .sign m k => retry (request d m)
      (fun i o => compile d (m::past) (k i o)) 512 0

private theorem markRetry (test : Output → Bool) (msg : Request)
    (k : Nat → Option Signature → Script) (n used : Nat) :
    mark test (retry msg k n used) =
      retriesFor msg (fun i o => mark test (k i o)) n used := by
  induction n generalizing used with
  | zero => rfl
  | succ n ih =>
    rw [retry,mark,retriesFor]
    apply congrArg (Play.sign msg)
    funext o
    cases o with
    | none => exact ih _
    | some => rfl

private theorem fitRetry (msg : Request) (k : Nat → Option Signature → Test)
    (q extra left used : Nat) (fit : ∀ i o n, extra ≤ n → Fits (k i o) q n) :
    Fits (retriesFor msg k left used) q (left+extra) := by
  induction left generalizing used with
  | zero => exact fit _ _ _ (by omega)
  | succ n ih =>
    rw [retriesFor,Fits]
    refine ⟨by omega,?_⟩
    intro o
    cases o with
    | none => rw [show n+1+extra-1 = n+extra by omega]; exact ih _
    | some => exact fit _ _ _ (by omega)

theorem fitCompile (test : Output → Bool) (d : DigestFn) (past : List Frame)
    (p : Search) (q s n : Nat) (fit : Budget p q s) (size : 512*s ≤ n) :
    Fits (mark test (compile d past p)) q n := by
  induction p generalizing past q s n with
  | stop => exact True.intro
  | submit => exact True.intro
  | query x k ih =>
    rw [Budget] at fit
    rw [compile,mark,Fits]
    exact ⟨fit.1,fun v => ih v _ _ _ _ (fit.2 v) size⟩
  | sign m k ih =>
    rw [Budget] at fit
    have := fit.1
    rw [compile,markRetry,show n = 512 + (n-512) by omega]
    apply fitRetry
    intro i o t ht
    exact ih i o _ _ _ _ (fit.2 _ _) (by omega)

theorem terminalEq (a : Matrix) (b : Relation) (f : Expand) (d : DigestFn)
    (past : List Frame) (m : Frame) (s : Signature) (base h : Oracle)
    (safe : Safe d past base h) :
    verify a (compress (neg b)) f d base (emit d past s (some m)) =
      grade a (neg b) f d (.target b base) past m s
        (h (point a (neg b) f (d m) s)) := by
  cases e : matching d past (d m) with
  | some old =>
    simp [emit,e,verify,grade,evidence,judge]
  | none =>
    have outside : ∀ old ∈ past, d old ≠ d m := by
      intro old mem eq
      exact List.find?_eq_none.mp e old mem (decide_eq_true eq)
    have fresh : m ∉ past := fun mem => outside m mem rfl
    have eq : h (point a (neg b) f (d m) s) = base (point a (neg b) f (d m) s) :=
      safe _ outside
    rw [eq,emit,if_pos e,grade]
    split
    · next win =>
      rw [transfer a (neg b) f d past m s base win]
      have ok := targetOfCheck a b f (d m) s base win.2.1 win.2.2.2
      simp only [evidence,e,judge,decide_eq_true ok]
    · next lose =>
      have no : ¬ (ResponseBound s.2.1 ∧ (digits 1536).xs.countP s.2.2 ≤ 55 ∧
          s.1 = base (checkPoint a (compress (neg b)) f (d m) s)) := by
        rw [pointEq] at lose
        exact fun ok => lose ⟨fresh,ok⟩
      simp only [verify,decide_eq_false no]

private theorem retryEq (step : Attempt) (msg : Request)
    (k l : Nat → Option Signature → Test) (inv : Oracle → Prop)
    (preserve : ∀ h, inv h → ∀ u v, inv (step msg u v h).2)
    (ih : ∀ i o n h, inv h →
      score draws.xs seeds.xs step (k i o) n h = score draws.xs seeds.xs step (l i o) n h)
    (left used n : Nat) (h : Oracle) (ok : inv h) :
    score draws.xs seeds.xs step (retriesFor msg k left used) n h =
      score draws.xs seeds.xs step (retriesFor msg l left used) n h := by
  induction left generalizing used n h with
  | zero => exact ih _ _ _ _ ok
  | succ j rec =>
    simp only [retriesFor,score]
    apply Fork.eqSum
    intro u
    apply Fork.eqSum
    intro v
    have next := preserve h ok u v
    cases e : step msg u v h with
    | mk o h' =>
      rw [e] at next
      cases o with
      | none => exact rec _ _ _ next
      | some => exact ih _ _ _ _ next

theorem pairScore (a : Matrix) (b : Relation) (f : Expand) (d : DigestFn)
    (past : List Frame) (p : Search) (base h : Oracle) (safe : Safe d past base h) (n : Nat) :
    score draws.xs seeds.xs (simulate a (Recovery.full (neg b)) f)
      (mark (verify a (compress (neg b)) f d base) (compile d past p)) n h =
    score draws.xs seeds.xs (simulate a (Recovery.full (neg b)) f)
      (expand 512 (client a (neg b) f d (.target b base) past p)) n h := by
  induction p generalizing past n h with
  | stop => rfl
  | submit o =>
    rw [compile,mark,client]
    cases decode o.1 o.2.2.1 with
    | none => rfl
    | some m =>
      simp only [finish,expand,score,terminalEq a b f d past m o.2 base h safe]
  | query x k ih =>
    simp only [compile,mark,client,expand,score]
    exact ih _ past h safe n
  | sign m k ih =>
    rw [compile,markRetry,client,expand]
    apply retryEq _ (request d m) _ _ (Safe d (m::past) base)
      (stepSafe a _ f d past m base) _ 512 0 n h (record d past base h safe m)
    intro i o t g ok
    exact ih i o (m::past) g ok t

#print axioms fitCompile
#print axioms terminalEq
#print axioms pairScore

end
end LatticePost.Ordinary
