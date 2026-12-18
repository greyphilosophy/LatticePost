import Hardness.Sparse
/-! Uniform comparison of adaptive classical tests. The same test interacts
    with each signer and the same table. There is no verification bit or
    source code identifying the system in the test's input. -/
namespace LatticePost.Barrier
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded Stream Wire
noncomputable section
set_option exponentiation.threshold 66000
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

private theorem countStep {D V : Type} (ds : List D) (vs : List V)
    (a b bad : D → V → Nat) (t w k : Nat)
    (point : ∀ d v, gap (a d v) (b d v) * k ≤ t*w + bad d v * k * w)
    (few : ∀ v, total ds (fun d => bad d v) * k ≤ ds.length) :
    gap (total ds (fun d => total vs (a d))) (total ds (fun d => total vs (b d))) * k
      ≤ (t+1) * (ds.length * (vs.length * w)) := by
  rw [PointMass.commute ds vs a, PointMass.commute ds vs b]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (gapSum _ _ _))
  rw [PointMass.scale]
  have per (v : V) :
      gap (total ds (fun d => a d v)) (total ds (fun d => b d v)) * k ≤
        ds.length * (t*w) + ds.length * w := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ (gapSum _ _ _))
    rw [PointMass.scale]
    apply Nat.le_trans (monotone _ (fun d => point d v))
    rw [plus,constant,← PointMass.scale,← PointMass.scale]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right w (few v)) _
  apply Nat.le_trans (boundSum _ _ _ per)
  exact Nat.le_of_eq (by rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]; congr 1 <;> ac_rfl)

def TestsClose (X : Family) : Prop :=
  ∀ (a : Matrix) (x : Witness) (f : Expand) (h : Oracle)
    (p : Wide.Test) (q t : Nat), ClassicalGame.Fits p q t →
      gap (score Wide.bundles.xs seeds.xs (author X a x f) p t h)
        (score Wide.bundles.xs seeds.xs (real (Wide.honest a (Recovery.secrets x) f)) p t h)
        * 2^14018 ≤ t * Wide.rolls t

theorem adaptiveClose {X : Family} (close : Close X) : TestsClose X := by
  intro a x f h p q t fit
  induction p generalizing h q t with
  | stop w =>
    rw [score,score]
    simp [gap]
  | ask y k ih =>
    rw [ClassicalGame.Fits] at fit
    exact ih (h y) h _ _ (fit.2 (h y))
  | sign m k ih =>
    rw [ClassicalGame.Fits] at fit
    cases t with
    | zero => exact False.elim (Nat.lt_irrefl 0 fit.1)
    | succ t =>
      let A := author X a x f
      let B := real (Wide.honest a (Recovery.secrets x) f)
      let next := fun (s : Wide.Action) (d : Wide.Bundle) (v : Seeds) =>
        score Wide.bundles.xs seeds.xs s (k (s m d v h).1) t (s m d v h).2
      rw [score,score,Wide.rolls,more]
      refine countStep _ _ (next A) (next B) (fun d v => changed X a x f m v h d)
        t (Wide.rolls t) _ ?_ (fun v => close a x f m v h)
      intro d v
      by_cases e : A m d v h = B m d v h
      · unfold next
        rw [e]
        exact Nat.le_trans (ih _ _ _ _ (fit.2 _)) (Nat.le_add_right _ _)
      · have one : changed X a x f m v h d = 1 := if_pos e
        simp only [one,Nat.one_mul,Nat.mul_comm (2^14018) (Wide.rolls t)]
        apply Nat.le_trans _ (Nat.le_add_left _ _)
        exact Nat.mul_le_mul_right _ (gapBound
          (scoreLe _ _ A _ _ _ (fit.2 _) _) (scoreLe _ _ B _ _ _ (fit.2 _) _))

structure Evidence (b : Body) (X : Family) : Prop extends Near b X where
  transcripts : TestsClose X

theorem actualEvidence (b : Body) : Evidence b actual :=
  ⟨actualNear b,adaptiveClose (actualNear b).close⟩

theorem patchedEvidence (b : Body) : Evidence b (patched b) :=
  ⟨patchedNear b,adaptiveClose (patchedNear b).close⟩

variable {R : Type} [Field R] [LinearOrder R] [OrderedRing R]

theorem sparseProbability (p : Payload) :
    (copyProbability (patched (template p)) (copier p) : R) = issued :=
  alwaysIssued (sparseWin p [] List.not_mem_nil)

theorem sparseLower (p : Payload) :
    1 - overhead ≤ (copyProbability (patched (template p)) (copier p) : R) := by
  rw [sparseProbability]
  exact issuedLower

theorem sparseHalf (p : Payload) :
    1 < 2 * (copyProbability (patched (template p)) (copier p) : R) := by
  rw [sparseProbability,← probabilityEq p]
  exact beatsHalf p

theorem evidenceBarrier (R : Type) [Field R] [LinearOrder R] [OrderedRing R] (p : Payload) :
    ¬ (∀ X, Evidence (template p) X → CopyHard R X) := by
  intro no
  have h := no _ (patchedEvidence _) _ (paid p).1
  have w := sparseHalf (R := R) p
  grind

theorem extraNeeded (R : Type) [Field R] [LinearOrder R] [OrderedRing R] (p : Payload)
    (P : Family → Prop) (bound : ∀ X, Evidence (template p) X → P X → CopyHard R X) :
    ¬P (patched (template p)) := by
  intro e
  have h := bound _ (patchedEvidence _) e _ (paid p).1
  have w := sparseHalf (R := R) p
  grind

#print axioms adaptiveClose
#print axioms actualEvidence
#print axioms patchedEvidence
#print axioms sparseProbability
#print axioms sparseLower
#print axioms sparseHalf
#print axioms evidenceBarrier
#print axioms extraNeeded
end
end LatticePost.Barrier
