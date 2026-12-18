import Hardness.Claim

/-! Compile the direct specification to the existing proof-carrying interpreter
    for any realization of exactly these coordinate maps. The fixed conjecture
    itself uses the direct specification and has no realization premise. -/
namespace LatticePost.Fixed
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded Stream Wire
noncomputable section
set_option exponentiation.threshold 66000
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LinearOrder R] [OrderedRing R]

abbrev Device (R : Type) [Field R] [LinearOrder R] [OrderedRing R] :=
  Paid.Board basis R Label Op (2^busWidth)

structure Realizes (s : R) (d : Device R) : Prop where
  initialEq : ∀ pk, d.start pk = initial pk
  gateEq : ∀ g, legal g → ∀ v, (d.instr g).gate.act v = act s g v
  injectEq : ∀ o v, (d.inject o).gate.act v = injectState o v
  busEq : d.bus = labels
  labelEq : d.label = label
  eventEq : d.event = event
  readEq : ∀ f r v, Paid.step d f r v = readState f r v

variable {s : R} {d : Device R} (h : Realizes s d)
include h

theorem circuitEq (ops : List Op) (good : ∀ g ∈ ops, legal g)
    (rot : Paid.Rotation basis R) (u : State R) :
    (ops.foldl (fun v g => Paid.follow (d.instr g) v) rot).gate.act u =
      circuit s ops (rot.gate.act u) := by
  induction ops generalizing rot with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,ih (fun k hk => good k (by simp [hk]))]
    simp only [Paid.follow,Gate.after,circuit,List.foldl_cons,h.gateEq g (good g (by simp))]

variable (p : Program) (a : Matrix) (rho : Seed) (pub : Ordinary.Public)
variable (sk : Witness) (f : Source)

theorem runEq (ok : syntaxOK p) (fuel w r t pc : Nat) (rot : Paid.Rotation basis R)
    (past : Issued Payload) (u : State R) :
    Paid.run d p a rho pub sk f fuel w r t pc rot past u =
    run s p a rho pub sk f fuel w r t pc past (rot.gate.act u) := by
  induction fuel generalizing w r t pc rot past u with
  | zero => rfl
  | succ fuel ih =>
    rw [Paid.run,run]
    cases k : p[pc]? with
    | none => rfl
    | some b =>
      have valid := (ok b (List.mem_of_getElem? k)).2.2.2
      by_cases fit : Paid.localPrice b ≤ w
      · simp only [if_pos fit,h.readEq,Paid.cycle,circuitEq h _ valid,h.busEq,h.labelEq,
          h.eventEq,ih,h.injectEq,Paid.idle,same]
        rfl
      · simp only [if_neg fit]

theorem scoreEq (ok : syntaxOK p) (w r t : Nat) (e : Aux) :
    Paid.success d p w r t e = score s p w r t e := by
  simp only [Paid.success,score,runEq h p _ _ _ _ _ ok,h.initialEq,Paid.idle,same]
  rfl

theorem asWire (ok : syntaxOK p) (w r t : Nat) :
    probability s p w r t =
      avg coins.xs (fun x => Wire.success (extras x) (Paid.strategy d p w r t)) := by
  simp only [probability,Paid.score,scoreEq h p ok]

#print axioms circuitEq
#print axioms runEq
#print axioms asWire
end
end LatticePost.Fixed
