import QuantumLift

/-! Apply the adaptive signing theorem to actual fresh-frame success.
    A single witness sample is fixed before averaging over matrices. -/
namespace LatticePost.QuantumForgery
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n k : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

variable {q t : Nat} (g : Case b R q t)

def game (a : Matrix) (p : Ordinary.Public) (act : Wide.Action) : R :=
  avg tables.xs fun h =>
    runQ a p g.expand (g.digest a p) act (g.strategy a p) [] h (g.start a p)

def publicKey (x : Witness) (a : Matrix) := Ordinary.compress (Recovery.sampleRelation a x)

def lpAt (x : Witness) (a : Matrix) : R :=
  game g a (publicKey x a) (real (Wide.honest a (Recovery.secrets x) g.expand))

def lp : R := avg (tuples 2816 9).xs fun x => avg setups.xs (lpAt g x)

def challengeTree (x : Witness) (a : Matrix) : PlayQ (extra b) R :=
  let p := publicKey x a
  compile a p g.expand (g.digest a p) (g.strategy a p) []

def initial (x : Witness) (a : Matrix) := blank (g.start a (publicKey x a))

theorem realEq (x : Witness) :
    experiment (Adaptive.actual (fun _ => Recovery.secrets x) (fun _ => g.expand))
      (challengeTree g x) (initial g x) = avg setups.xs (lpAt g x) := by
  simp only [experiment,scoreQ,challengeTree,initial,compileEq,Adaptive.actual]
  rfl

theorem simEq (x : Witness) :
    experiment (ideal (relationKey (fun _ => Recovery.secrets x)) (fun _ => g.expand))
      (challengeTree g x) (initial g x) =
    avg setups.xs (fun a => fullScore g a (Recovery.sampleRelation a x)) := by
  simp only [experiment,scoreQ,challengeTree,initial,compileEq,ideal,relationKey,
    ← Recovery.fullSample]
  apply congrArg (avg setups.xs)
  funext a
  apply congrArg (avg tables.xs)
  funext h
  exact clientEq a (Recovery.sampleRelation a x) g.expand _ _ rfl _ [] [] h _

theorem replacement (hq : q ≤ 2^125) (ht : t ≤ 2^104) :
    lp g ≤ structured (fullScore g) + (Nat.cast (2^918 : Nat) : R)⁻¹ := by
  have fit (x : Witness) (a : Matrix) : FitsQ (Adaptive.limit+1) 1 (2^104)
      (challengeTree g x a) := by
    apply fitCompile _ _ _ _ _ _ (q := q)
    · exact more _ _ ht (g.budget a _)
    · unfold Adaptive.limit
      omega
  have norm (x : Witness) (a : Matrix) : energy (coords (extra b)) (initial g x a) ≤ 1 := by
    rw [initial,blankNorm,g.norm]
    exact Preorder.le_refl _
  have step (x : Witness) := (signingSimulation (fun _ => Recovery.secrets x)
    (fun _ => g.expand) (challengeTree g x) (fit x) (initial g x) (norm x)).1
  simp only [realEq,simEq] at step
  have h := avgLe (tuples 2816 9).xs step
  rw [avgSub,avgConst _ secretCount] at h
  unfold lp structured
  exact subToAdd h
where
  more (tree : SearchQ b R) (n : Nat) {s t' : Nat} (h : s ≤ t') (w : Within n s tree) :
      Within n t' tree := by
    induction tree generalizing n s t' with
    | stop => trivial
    | submit _ _ => exact w
    | read _ _ ih => exact ⟨w.1,ih _ h w.2⟩
    | see _ _ _ ih => exact fun j => ih j _ h (w j)
    | attempt _ _ ih => exact ⟨Nat.lt_of_lt_of_le w.1 h,
        fun j => ih j _ (Nat.sub_le_sub_right h 1) (w.2 j)⟩
  subToAdd {x y z : R} (h : x-y ≤ z) : x ≤ y+z := by grind

#print axioms realEq
#print axioms simEq
#print axioms replacement
end
end LatticePost.QuantumForgery
