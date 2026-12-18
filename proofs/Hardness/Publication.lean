import Hardness.Marginal
/-! Public postprocessing of an accepted reply. The action shares the
    identical private attempt, rejection, random table, and updated table
    with the underlying signer. The public read is explicitly charged. -/
namespace LatticePost.Barrier
open PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded Stream Wire
noncomputable section
set_option exponentiation.threshold 66000
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def stamp (X : Route) (m : Wide.Msg) (h : Oracle) (s : Signature) : Signature :=
  (h (X m s), s.2)

def published (X : Route) (step : Wide.Action) : Wide.Action :=
  fun m d v h =>
    let z := step m d v h
    (z.1.map (stamp X m z.2),z.2)

theorem sameRelease (X : Route) (step : Wide.Action) (m : Wide.Msg)
    (d : Wide.Bundle) (v : Seeds) (h : Oracle) :
    (published X step m d v h).1.map Prod.snd = (step m d v h).1.map Prod.snd ∧
    (published X step m d v h).2 = (step m d v h).2 ∧
    ((published X step m d v h).1 = none ↔ (step m d v h).1 = none) := by
  unfold published
  cases step m d v h with
  | mk out _ => cases out <;> simp [stamp]

theorem sameBytes (X : Route) (m : Wide.Msg) (h : Oracle) (s : Signature) :
    (packSig (stamp X m h s)).drop 48 = (packSig s).drop 48 := by
  simp [packSig,stamp]

def compile (X : Route) : Wide.Test → Wide.Test
  | .stop w => .stop w
  | .ask x k => .ask x (fun y => compile X (k y))
  | .sign m k => .sign m fun reply =>
    match reply with
    | none => compile X (k none)
    | some s => .ask (X m s) fun u => compile X (k (some (u,s.2)))

theorem compileScore (X : Route) (act : Wide.Action) (p : Wide.Test)
    (t : Nat) (h : Oracle) :
    score Wide.bundles.xs seeds.xs (published X act) p t h =
    score Wide.bundles.xs seeds.xs act (compile X p) t h := by
  induction p generalizing t h with
  | stop _ => rfl
  | ask _ _ ih => exact ih _ _ _
  | sign m k ih =>
    rw [compile,score,score]
    apply congrArg (total Wide.bundles.xs)
    funext d
    apply congrArg (total seeds.xs)
    funext v
    unfold published
    cases act m d v h with
    | mk out _ => cases out <;> apply ih

theorem compileFits (X : Route) (p : Wide.Test) (q t : Nat) (fit : ClassicalGame.Fits p q t)
    (k : Nat) (cost : q+t ≤ k) : ClassicalGame.Fits (compile X p) k t := by
  induction p generalizing q t k with
  | stop _ => trivial
  | ask x f ih =>
    rw [ClassicalGame.Fits] at fit
    rw [compile,ClassicalGame.Fits]
    have := fit.1
    exact ⟨by omega,fun v => ih v _ _ (fit.2 v) _ (by omega)⟩
  | sign m f ih =>
    rw [ClassicalGame.Fits] at fit
    rw [compile,ClassicalGame.Fits]
    have := fit.1
    refine ⟨fit.1,?_⟩
    intro o
    cases o with
    | none => exact ih none _ _ (fit.2 _) _ (by omega)
    | some s =>
      exact ⟨by omega,fun v => ih (some (v,s.2)) _ _ (fit.2 _) _ (by omega)⟩

theorem exactFresh (a : Matrix) (sk : Secrets) (f : Expand) (X : Route)
    (p : Wide.Test) (t : Nat) (h : Oracle) :
    score Wide.bundles.xs seeds.xs (published X (fresh (Wide.honest a sk f))) p t h =
    score Wide.bundles.xs seeds.xs (published X (Wide.simulated a (relation a sk) f)) p t h := by
  rw [compileScore,compileScore,Wide.scoreEq]

def tests (X : Matrix → Route) (p : Matrix → Wide.Test) :=
  fun a => compile (X a) (p a)

theorem counts (X : Matrix → Route) (step : Matrix → Wide.Action)
    (p : Matrix → Wide.Test) (t : Nat) :
    Wide.wins (fun a => published (X a) (step a)) p t =
    Wide.wins step (tests X p) t := by
  unfold Wide.wins tests
  apply congrArg (total setups.xs)
  funext a
  apply congrArg (total tables.xs)
  funext h
  exact compileScore _ _ _ _ _

def Simulation (X : Matrix → Route) : Prop :=
  ∀ (sk : Matrix → Secrets) (f : Matrix → Expand) (p : Matrix → Wide.Test) (q t : Nat),
    (∀ a, ClassicalGame.Fits (p a) q t) →
    gap (Wide.wins (fun a => published (X a) (real (Wide.honest a (sk a) (f a)))) p t)
      (Wide.wins (fun a => published (X a) (Wide.simulated a (relation a (sk a)) (f a))) p t)
       * 2^2301 ≤ Wide.population t * charge (q+t) t

theorem simulation (X : Matrix → Route) : Simulation X := by
  intro sk f p q t fit
  rw [counts X (fun a => real (Wide.honest a (sk a) (f a))),
      counts X (fun a => Wide.simulated a (relation a (sk a)) (f a))]
  exact Wide.simulation sk f (tests X p) (q+t) t
    (fun a => compileFits _ _ _ _ (fit a) _ (Nat.le_refl _))

#print axioms sameRelease
#print axioms sameBytes
#print axioms compileFits
#print axioms exactFresh
#print axioms simulation
end
end LatticePost.Barrier
