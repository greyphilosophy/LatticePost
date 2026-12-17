import QuantumHistory

/-! Induction over the actual game. No assumed hybrids or supplied continuation bounds. -/
namespace LatticePost.Adaptive
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform
noncomputable section
attribute [local instance] Semiring.natCast
variable {R I X Y : Type} {n k : Nat} [CommRing R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n} {N c t : Nat}

variable [Fractions R]

theorem seenScore (act : Wide.Action) (U : History I R) (xs : Space X k) (lab : I → X)
    (next : X → PlayQ b R) :
    scoreQ act (.see xs lab next) U =
      sum xs.xs (fun j => scoreQ act (next j) (fun h => part lab j (U h))) := by
  simp only [scoreQ,play,avgSum]

omit [Fractions R] in
private theorem combine (s a b c t fee : R) (old : s*(a-b) ≤ t*fee)
    (new : s*(b-c) ≤ fee) : s*(a-c) ≤ (t+1)*fee := by grind

/-- A history is a subnormalized vector for every table. It need not
    be independent of that table. This is essential in the sign case. -/
theorem adaptive (r : Scheme) (p : Nat)
    (atoms : ∀ m, Atom Wide.bundles.xs (r.point m) p)
    (s : R) (hs : 0 ≤ s) (tree : PlayQ b R) (fit : FitsQ N c t tree)
    (hc : 0 < c) (U : History I R) :
    s * (scoreQ (real r) tree U - scoreQ (fresh r) tree U) ≤
      Nat.cast t * charge b N c s p U := by
  induction tree generalizing c t U with
  | stop e =>
    have nn := OrderedRing.mul_nonneg (natPos t) (chargePos (b := b) hc (show c ≤ N from fit) U s p)
    simp only [scoreQ,play,AddCommGroup.sub_self,Semiring.mul_zero]
    exact nn
  | read q next ih =>
    rw [FitsQ] at fit
    exact Preorder.le_trans (ih fit.2 (Nat.succ_pos _) (fun h => (gate q h).act (U h)))
      (OrderedRing.mul_le_mul_of_nonneg_left (readCharge hc N s p U q) (natPos _))
  | see xs lab next ih =>
    rw [FitsQ] at fit
    have h := sumLe xs.xs (fun j => ih j (fit.2 j) hc (fun o => part lab j (U o)))
    rw [scalar,sumSub,scalar,seenCharge] at h
    rw [seenScore,seenScore]
    exact h
  | sign m next ih =>
    rw [FitsQ] at fit
    obtain ⟨le,ht,fit⟩ := fit
    cases t with
    | zero => omega
    | succ t =>
      rw [priorReal,Semiring.natCast_succ]
      refine combine _ _ (prior r m next U (fresh r)) _ _ _ ?_
        (switchMean r p m (atoms m) next (fit none) hc le U s hs)
      have per (d : Wide.Bundle) :
          s * (stage r m next U (real r) d - stage r m next U (fresh r) d) ≤
            Nat.cast t * charge b N c s p U := by
        have h := sumLe seeds.xs (fun j => ih (r.check m d j) (fit _) (Nat.succ_pos _)
          (observed (r.point m d) U j))
        rw [scalar,sumSub,scalar] at h
        rw [priorBranches,priorBranches]
        exact Preorder.le_trans h (OrderedRing.mul_le_mul_of_nonneg_left
          (observedCharge hc N s p _ U) (natPos _))
      have h := avgLe Wide.bundles.xs per
      rw [avgMul,avgSub,avgConst _ Wide.nonempty] at h
      exact h

/-- At the root the input state is independent of the random oracle. -/
theorem startCharge (b : Space I n) (N : Nat) (start : 1 ≤ N)
    (s : R) (p : Nat) (u : I → R) (norm : energy (coords b) u ≤ 1) :
    charge b N 1 s p (fun _ => u) ≤
      1 + rate p * (8 * s^2 * (Nat.cast N : R)^2) := by
  have zero : spread b u (fun _ => u) = 0 := by
    simp only [spread,sep,AddCommGroup.sub_self,energyZero,sumZero]
  have small : budget b N 1 u (fun _ => u) ≤ 4 * (Nat.cast N : R)^2 := by
    unfold budget room
    rw [zero,Semiring.mul_zero,Semiring.natCast_one]
    have n := natPos (R := R) N
    have h := natLe (R := R) start
    rw [Semiring.natCast_one] at h
    have pos := OrderedRing.mul_nonneg n
      (OrderedRing.mul_nonneg (by grind : (0:R) ≤ 4)
        (by grind : (0:R) ≤ Nat.cast N - 1))
    have cap := OrderedRing.mul_le_mul_of_nonneg_left norm pos
    grind
  have eq : charge b N 1 s p (fun _ => u) =
      energy (coords b) u + (rate p * (2 * s^2)) * budget b N 1 u (fun _ => u) := by
    unfold charge fee
    simp only [avgConst _ seedCount,avgConst _ oracleCount]
  rw [eq]
  refine OrderedAdd.add_le_add norm (Preorder.le_trans
    (OrderedRing.mul_le_mul_of_nonneg_left small (factorPos s p)) ?_)
  grind

theorem fixedMatrix (a : Matrix) (sk : Secrets) (f : Expand) (s : R) (hs : 0 ≤ s)
    (tree : PlayQ b R) (fit : FitsQ (N+1) 1 t tree)
    (u : I → R) (norm : energy (coords b) u ≤ 1) :
    s * (scoreQ (real (Wide.honest a sk f)) tree (fun _ => u) -
         scoreQ (Wide.simulated a (relation a sk) f) tree (fun _ => u)) ≤
      Nat.cast t * (1 + rate (Wide.peak a) * (8 * s^2 * (Nat.cast (N+1) : R)^2)) := by
  have h := adaptive (Wide.honest a sk f) (Wide.peak a) (Wide.atoms a)
    s hs tree fit (by decide) (fun _ => u)
  have eq : scoreQ (fresh (Wide.honest a sk f)) tree (fun _ => u) =
      scoreQ (Wide.simulated a (relation a sk) f) tree (fun _ => u) := by
    unfold scoreQ
    apply congrArg (avg tables.xs)
    funext o
    exact slideGame a sk f tree o u
  rw [eq] at h
  exact Preorder.le_trans h (OrderedRing.mul_le_mul_of_nonneg_left
    (startCharge b (N+1) (by omega) s (Wide.peak a) u norm) (natPos _))

#print axioms adaptive
#print axioms startCharge
#print axioms fixedMatrix
end
end LatticePost.Adaptive
