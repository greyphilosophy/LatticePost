import QuantumPlay

/-! The continuation after a rejected write can make fresh signing requests. -/
namespace LatticePost.Adaptive
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform
noncomputable section
attribute [local instance] Semiring.natCast
variable {R I X Y : Type} {n k : Nat} [CommRing R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n} {N c t : Nat}

def up (z : R) := if z ≤ 0 then 0 else z

omit [OrderedRing R] in
theorem upPos (z : R) : 0 ≤ up z := by
  unfold up
  split
  · exact Preorder.le_refl _
  · rename_i n; exact (LinearOrder.le_total _ _).resolve_right n
theorem upLe (z : R) : z ≤ up z := by unfold up; grind
omit [OrderedRing R] in
theorem upBound {z w : R} (h : z ≤ w) (p : 0 ≤ w) : up z ≤ w := by unfold up; grind

theorem upSum (xs : List X) (f : X → R) : up (sum xs f) ≤ sum xs (fun x => up (f x)) :=
  upBound (sumLe xs (fun _ => upLe _)) (sumPos xs _ (fun _ => upPos _))

variable [Fractions R]

theorem upAvg (xs : List X) (f : X → R) : up (avg xs f) ≤ avg xs (fun x => up (f x)) :=
  upBound (avgLe xs (fun _ => upLe _))
    (OrderedRing.mul_nonneg (Fractions.pos _) (sumPos xs _ (fun _ => upPos _)))

def penalty (r : Scheme) (p : PlayQ b R) (s : R) (h o : Oracle) (u w : I → R) :=
  up (s * (play (fresh r) p h u - play (fresh r) p o w) - energy (coords b) u)

/-- Spending one more step without querying the changed table is harmless. -/
theorem tick (b : Space I n) (N c : Nat) (pos : 0 < c) (u : I → R) (v : Input → I → R) :
    budget b N (c+1) u v ≤ budget b N c u v := by
  unfold budget
  apply roomStep pos
  have hd := spreadNonneg b u v
  have hp := natPos (R := R) c
  have hx : 0 ≤ 4 * Nat.cast c * (Nat.cast c + 1) * energy (coords b) u :=
    OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg (by grind) hp) (by grind)) (positiveEnergy b u)
  grind

omit [Fractions R] in
theorem sendNear (h : Oracle) (g : Input → Oracle) (near : Near h g)
    (i : Input) (v : Seeds) (out : Option Signature) :
    Near (send i v out h).2 (fun x => (send i v out (g x)).2) := by
  intro x y e
  cases out with
  | none => exact near x y e
  | some => simp only [send,ClassicalStep.put,near x y e]

/-- Different tables may disagree on their designated address. In both
    worlds the trial output uses fresh coins, and a later success can
    overwrite that address. No bound is assumed on the continuation. -/
theorem tail (r : Scheme) (p : PlayQ b R) (fit : FitsQ N c t p) (hc : 0 < c)
    (s : R) (hs : 0 ≤ s) (h : Oracle) (g : Input → Oracle) (near : Near h g)
    (u : I → R) (v : Input → I → R) :
    sum addresses.xs (fun x => penalty r p s h (g x) u (v x)) ≤
      s^2 * budget b N c u v := by
  induction p generalizing c t h g u v with
  | stop e =>
    refine Preorder.le_trans ?_ (OrderedRing.mul_le_mul_of_nonneg_left
      (floorBudget b hc fit u v) OrderedRing.sq_nonneg)
    unfold spread
    rw [← scalar]
    apply sumLe
    intro x
    have h1 := eventGap b e.yes u (v x) s hs
    unfold penalty
    rw [play,play]
    apply upBound (by grind)
    exact OrderedRing.mul_nonneg OrderedRing.sq_nonneg (positiveEnergy b _)
  | read r' next ih =>
    rw [FitsQ] at fit
    have hh := ih fit.2 (by omega) h g near ((gate r' h).act u) (fun x => (gate r' (g x)).act (v x))
    simp only [penalty,Gate.preserve] at hh
    simp only [penalty,play]
    exact Preorder.le_trans hh (OrderedRing.mul_le_mul_of_nonneg_left
      (readBudget N c hc r' h g near u v) OrderedRing.sq_nonneg)
  | see bs lab next ih =>
    rw [FitsQ] at fit
    have hh := sumLe bs.xs (fun j =>
      ih j (fit.2 j) hc h g near (part lab j u) (fun x => part lab j (v x)))
    rw [exchange,scalar,splitBudget] at hh
    refine Preorder.le_trans (sumLe addresses.xs ?_) hh
    intro x
    refine Preorder.le_trans ?_ (upSum bs.xs (fun j =>
      s * (play (fresh r) (next j) h (part lab j u) -
           play (fresh r) (next j) (g x) (part lab j (v x))) - energy (coords b) (part lab j u)))
    rw [sumSub,scalar,sumSub]
    unfold part
    rw [partition]
    exact Preorder.le_refl _
  | sign m next ih =>
    rw [FitsQ] at fit
    let o := fun d v => r.check m d v
    let ht := fun d v h => (send (r.point m d) v (o d v) h).2
    let a := fun d z x =>
      s * (play (fresh r) (next (o d z)) (ht d z h) u -
        play (fresh r) (next (o d z)) (ht d z (g x)) (v x)) - energy (coords b) u
    have per (d : Wide.Bundle) (z : Seeds) :
        sum addresses.xs (fun x => up (a d z x)) ≤ s^2 * budget b N c u v := by
      have hh := ih (o d z) (fit.2.2 _) (by omega) (ht d z h) (fun x => ht d z (g x))
        (sendNear h g near _ _ _) u v
      exact Preorder.le_trans hh (OrderedRing.mul_le_mul_of_nonneg_left
        (tick b N c hc u v) OrderedRing.sq_nonneg)
    have hh := avgLe Wide.bundles.xs (fun d => avgLe seeds.xs (per d))
    simp only [avgConst _ seedCount,avgConst _ Wide.nonempty,avgSum] at hh
    refine Preorder.le_trans (sumLe addresses.xs ?_) hh
    intro x
    have av := Preorder.le_trans (upAvg Wide.bundles.xs (fun d => avg seeds.xs (fun z => a d z x)))
      (avgLe Wide.bundles.xs (fun d => upAvg seeds.xs (fun z => a d z x)))
    simp only [a,avgSub,avgMul,avgConst _ seedCount,avgConst _ Wide.nonempty] at av
    exact av

#print axioms sendNear
#print axioms tail
end
end LatticePost.Adaptive
