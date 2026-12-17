import QuantumCollision
import QuantumChecks

/-! Exercise the actual forgery interface with interference, retry,
    a read after success and a final submission. -/
namespace LatticePost.QuantumForgery
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n k : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

open Adaptive.Examples
variable (addr : Fin 2 → Input) (msg : Fin 2 → Frame) (out : Fin 2 → Frame)

def afterAttempt (s : Signature) : SearchQ basis R :=
  .read (probe addr true) <| .read (probe addr false) <|
    .see (digits 2) path fun j => .submit (out j) s

def exampleSearch : SearchQ basis R :=
  .read (probe addr true) <| .read (probe addr false) <|
    .see (digits 2) path fun j => .attempt (msg j) fun ans =>
      match ans with
      | some s => afterAttempt addr out s
      | none => .attempt (msg j) fun final =>
          match final with
          | none => .stop
          | some s => afterAttempt addr out s

/-- The fifth read is the verifier. Even a retry must reserve it. -/
theorem exactBudget (q t : Nat) :
    Within q t (exampleSearch (R := R) addr msg out) ↔ 5 ≤ q ∧ 2 ≤ t := by
  simp only [exampleSearch,Within]
  constructor
  · intro h
    have a := (h.2.2 0).2 none
    simp only [Within] at a
    have k := a.2 (some default)
    simp only [afterAttempt,Within] at k
    have r := k.2.2 0
    omega
  · intro h
    refine ⟨by omega,by omega,fun j => ⟨by omega,?_⟩⟩
    intro ans
    cases ans with
    | some s =>
      simp only [afterAttempt,Within]
      exact ⟨by omega,by omega,fun _ => by omega⟩
    | none =>
      rw [Within]
      refine ⟨by omega,?_⟩
      intro final
      cases final with
      | none => trivial
      | some s =>
        simp only [afterAttempt,Within]
        exact ⟨by omega,by omega,fun _ => by omega⟩

theorem routedInterference (base : Oracle) (old latest : Seeds)
    (distinct : addr 0 ≠ addr 1)
    (even : (base (addr 0) 0).val % 2 = 0) (odd : (latest 0).val % 2 = 1) :
    let w : View := [(addr 1,latest),(addr 1,old)]
    (Adaptive.gate (route (probe addr false) w) base).act
      ((Adaptive.gate (route (probe addr true) w) base).act (Examples.initial (R := R))) =
      (fun i => if i = 3 then 1 else 0) := by
  dsimp only
  rw [routeEq,routeEq]
  apply interference
  · simp [viewed,answer,distinct,even]
  · simp [viewed,answer,odd]

def scenario (d : DigestFn) (f : Expand) : Case basis R 5 2 where
  expand := f
  digest _ _ := d
  strategy _ _ := exampleSearch addr msg out
  start _ _ := Examples.initial
  norm _ _ := Examples.initialNorm
  budget _ _ := (exactBudget addr msg out 5 2).2 (by decide)

theorem exampleReduction (d : DigestFn) (f : Expand) :
    let g := scenario (R := R) addr msg out d f
    lp g ≤ structured (rounded g) + 2 * advantage (pairedTest g) +
      uniform (collisionScore g) + (Nat.cast (2^918 : Nat) : R)⁻¹ :=
  reduction _ (by decide) (by decide)

#print axioms exactBudget
#print axioms routedInterference
#print axioms exampleReduction
end
end LatticePost.QuantumForgery
