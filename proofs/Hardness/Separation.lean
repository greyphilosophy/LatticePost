import Hardness.Readiness
/-! The no-signing comparison uses the original finite raw setup, auxiliary
    tables, failure convention and half-success threshold. The program
    class is the straight-line copier defined in Counter, not Fixed.Program. -/
namespace LatticePost.Barrier
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded Stream Wire
noncomputable section
set_option exponentiation.threshold 66000
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LinearOrder R] [OrderedRing R]

def copyScore (X : Family) (c : Copier) (e : Aux) : R := sampleRaw fun z mat small root key =>
  let x := small key.2.1
  let pk := publicKey x (mat key.1)
  killed (ready z key) (avg tables.xs fun h =>
    killed (Wins X c [] (mat key.1) key.1 pk e root z h) (1:R))

def copyProbability (X : Family) (c : Copier) : R :=
  avg Fixed.coins.xs fun u => copyScore X c (Fixed.extras u)

abbrev issued : R := Baseline.good R

theorem perfect {X : Family} {c : Copier} (e : Aux)
    (winAll : ∀ a rho pub r pad h, Wins X c [] a rho pub e r pad h) :
    (copyScore X c e : R) = issued := by
  have win (a rho pk r z h) :
      killed (Wins X c [] a rho pk e r z h) (1:R) = 1 :=
    if_pos (winAll _ _ _ _ _ _)
  simp only [copyScore,win,avgConst _ oracleCount]
  exact Baseline.actualReady

theorem alwaysIssued {X : Family} {c : Copier}
    (winAll : ∀ a rho pub e r pad h, Wins X c [] a rho pub e r pad h) :
    (copyProbability X c : R) = issued := by
  have hc : 0 < Fixed.coins.xs.length := tabPos _ _
  have same (e : Aux) := perfect (R := R) e (fun a rho pub => winAll a rho pub e)
  simp only [copyProbability,same,avgConst _ hc]

theorem probabilityEq (p : Payload) :
    (copyProbability exampleSystem (copier p) : R) = issued :=
  alwaysIssued (easy p [] List.not_mem_nil)

theorem issuedLower : 1 - overhead ≤ (issued : R) := by
  have loss : (1:R) - issued ≤ overhead := Baseline.readyBound
  grind

theorem successLower (p : Payload) :
    1 - overhead ≤ (copyProbability exampleSystem (copier p) : R) := by
  rw [probabilityEq]
  exact issuedLower

theorem beatsHalf (p : Payload) :
    1 < 2 * (copyProbability exampleSystem (copier p) : R) := by
  have h := successLower (R := R) p
  have s := smallOverhead (R := R)
  grind

def CopyHard (R : Type) [Field R] [LinearOrder R] [OrderedRing R] (X : Family) : Prop :=
  ∀ c, fitsCopy c → 2 * (copyProbability X c : R) < 1

theorem probabilityBarrier (R : Type) [Field R] [LinearOrder R] [OrderedRing R] :
    ¬ (∀ X, Shared X → CopyHard R X) := by
  intro absurdBound
  have h := absurdBound exampleSystem exampleShared _ (paid fixedMessage).1
  have w := beatsHalf (R := R) fixedMessage
  grind

#print axioms probabilityEq
#print axioms successLower
#print axioms beatsHalf
#print axioms probabilityBarrier
end
end LatticePost.Barrier
