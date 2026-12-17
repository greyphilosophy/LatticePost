import PairedTest
import ForgeryChecks

/-! With zero signing requests the comparison holds pointwise,
    without simulation, uniform keys, hash idealization or MLWE. -/
namespace LatticePost.Ordinary
open Classical PointMass ClassicalGame Transform Bounds Forgery
noncomputable section
set_option exponentiation.threshold 42000

open ClassicalStep
attribute [local irreducible] decode

def forward : Search → Reader
  | .stop => .stop none
  | .submit o => .stop ((decode o.1 o.2.2.1).map (fun m => (m,o.2)))
  | .query x k => .ask x fun v => forward (k v)
  | .sign _ _ => .stop none

private theorem terminal (a : Matrix) (t : Relation) (f : Expand) (d : DigestFn)
    (s : Signature) (m : Frame) (base : Oracle) :
    grade a t f d .forgery [] m s (base (point a t f (d m) s)) =
      verify a (compress t) f d base (some (m,s)) := by
  apply Bool.eq_iff_iff.mpr
  rw [gradeForgery,pointEq,verify,decide_eq_true_eq]
  simp [Win]

/-- The reader makes at most q calls plus the independent judge's read.
    Its score is exactly the LP score for each fixed oracle. -/
theorem noSigning (a : Matrix) (t : Relation) (f : Expand) (d : DigestFn)
    (p : Search) (q : Nat) (fit : Budget p q 0) (step : Attempt) (base : Oracle)
    (ds : List Draws) (vs : List Seeds) :
    (Fork.reads base (forward p)).length ≤ q ∧
    score ds vs step (expand 512 (client a t f d .forgery [] p)) 0 base =
      bit (verify a (compress t) f d base (Fork.run base (forward p)) = true) := by
  induction p generalizing q with
  | stop => exact ⟨Nat.zero_le _,rfl⟩
  | submit o =>
    rw [client,forward]
    cases decode o.1 o.2.2.1 with
    | none => exact ⟨Nat.zero_le _,rfl⟩
    | some m =>
      refine ⟨Nat.zero_le _,?_⟩
      simp only [finish,expand,score,terminal,Fork.run,Option.map_some,bit,ways,Nat.pow_zero]
  | query x k ih =>
    rw [Budget] at fit
    obtain ⟨size,h⟩ := ih (base x) _ (fit.2 (base x))
    rw [client,expand,score,forward,Fork.run,Fork.reads,List.length_cons]
    exact ⟨by omega,h⟩
  | sign m k ih =>
    rw [Budget] at fit
    exact False.elim (Nat.lt_irrefl _ fit.1)

namespace Checks

theorem endpoints :
    (first 0,span 0) = (0,4097) ∧
    (first 1,span 1) = (4097,8192) ∧
    (first 1023,span 1023) = (8376321,4096) ∧
    bucket 4096 = 0 ∧ bucket 4097 = 1 ∧
    bucket 8376320 = 1022 ∧ bucket 8376321 = 1023 ∧ bucket 8380416 = 1023 := by
  decide +kernel

/-- Distinct profiles with the same digest are filtered out, even if
    the earlier signing call returned no signature. -/
theorem collisionFiltered (v : Seeds) (mu : Digest) :
    emit (fun _ => mu) [Forgery.Checks.ones .bytes320] (Forgery.Checks.sample v)
      (some (Forgery.Checks.ones .bytes413)) = none := by
  simp [emit,matching]

/-- Even a constant challenge expansion cannot make unequal seeds pass. -/
theorem seedMismatch (a : Matrix) (p : Public) (d : DigestFn) (m : Frame)
    (c : Challenge) (s : Signature) (v : Seeds) (ne : s.1 ≠ v) :
    verify a p (fun _ => c) d (fun _ => v) (some (m,s)) = false := by
  simp [verify,ne]

end Checks

#print axioms noSigning
#print axioms Checks.endpoints
#print axioms Checks.collisionFiltered
#print axioms Checks.seedMismatch

end
end LatticePost.Ordinary
