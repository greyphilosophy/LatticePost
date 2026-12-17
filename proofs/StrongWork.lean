import StrongMatrix
import RoundedEndpoint

/-! Pathwise reservation for the additional matrix client. The schedule
    is conditional on implementations of the listed operations. -/
namespace LatticePost.Strong
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

open FullColumn
def readPrice := 2^22 + 3976
def trialPrice := 2^26 + 2^20
def finalPrice (n : Nat) := 2^27 + n*1024
def reserve (r t : Nat) := r*readPrice + t*trialPrice + finalPrice t
def bill (w r t : Nat) := w + 2^26 + 2^24 + reserve r t

/-- Each successful reply may add one packed record. Every attempt is
    charged, including rejection and the path to a fatal stop. -/
def funded (cap : Nat) : Wire.Program b R → Nat → Nat → Prop
  | .stop, n, _ => n ≤ cap
  | .submit _ _, n, credit => n ≤ cap ∧ finalPrice n ≤ credit
  | .read _ next, n, credit => readPrice ≤ credit ∧ funded cap next n (credit-readPrice)
  | .see _ _ next, n, credit => ∀ j, funded cap (next j) n credit
  | .attempt _ next, n, credit =>
    trialPrice ≤ credit ∧ ∀ o, funded cap (next o) (n + if o.isSome then 1 else 0)
      (credit-trialPrice)

theorem path (cap : Nat) (tree : Wire.Program b R) (n : Nat)
    (fit : Wire.WithinWire r t tree) (room : n+t ≤ cap) :
    funded cap tree n (r*readPrice + t*trialPrice + finalPrice cap) := by
  induction tree generalizing r t n with
  | stop => simp only [funded]; omega
  | submit =>
    rw [funded]
    unfold finalPrice
    omega
  | see bs lab next ih => exact fun j => ih j n (fit j) room
  | read op next ih =>
    rw [Wire.WithinWire] at fit
    rw [funded]
    cases r with
    | zero => exact False.elim (Nat.lt_irrefl _ fit.1)
    | succ r =>
      rw [Nat.succ_mul]
      refine ⟨by omega,?_⟩
      rw [show r*readPrice + readPrice + t*trialPrice + finalPrice cap - readPrice =
        r*readPrice + t*trialPrice + finalPrice cap by omega]
      exact ih n fit.2 room
  | attempt msg next ih =>
    rw [Wire.WithinWire] at fit
    rw [funded]
    cases t with
    | zero => exact False.elim (Nat.lt_irrefl _ fit.1)
    | succ t =>
      rw [Nat.succ_mul]
      refine ⟨by omega,fun o => ?_⟩
      have h : n + (if o.isSome then 1 else 0) + t ≤ cap := by split <;> omega
      rw [show r*readPrice + (t*trialPrice+trialPrice) + finalPrice cap - trialPrice =
        r*readPrice + t*trialPrice + finalPrice cap by omega]
      exact ih o _ (fit.2 o) h

theorem logStep (past : History) (msg : Wire.Payload) (o : Option Signature) :
    (logReply past msg o).length = past.length + (if o.isSome then 1 else 0) := by
  cases o <;> simp [logReply]

theorem recordRoom : 1+1440+3309+768 ≤ 8192 ∧ 8192*8 = 512*128 := by decide +kernel

theorem schedule (g : Wire.Strategy b R r t) (pk : List Byte) :
    funded t (g.search pk) 0 (reserve r t) := path t _ _ (g.cap pk) (by omega)

theorem cost {w : Nat} (budget : original w r t ≤ 2^128) :
    bill w r t ≤ ceiling ∧ t*(8192*8) ≤ 2^118 := by
  have ht := (room w budget).2.1
  unfold original at budget
  unfold bill reserve readPrice trialPrice finalPrice ceiling
  omega

#print axioms path
#print axioms logStep
#print axioms recordRoom
#print axioms schedule
#print axioms cost
end
end LatticePost.Strong
