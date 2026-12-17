import StreamMonitor

/-! Adaptive overflow bound with a fixed expansion tape, including all prior queries. -/
namespace LatticePost.Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

variable (e : Aux) (s : Scheme) (d : DigestFn) {t q : Nat}

theorem freshOverflow (tree : SearchQ b R) (fit : QuantumForgery.Within q t tree)
    (h : Oracle) (u : I → R) :
    Adaptive.play (fresh (marked e s)) (monitor d tree) h u ≤
      Nat.cast t * badMean e * energy (coords b) u := by
  have nn (w : I → R) (k : Nat) := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (natPos k) (hitPos e)) (positiveEnergy b w)
  induction tree generalizing h u q t with
  | stop | submit _ _ => simp only [monitor,stopEq,Bool.false_eq_true,if_false]; exact nn u t
  | read op next ih =>
    rw [monitor,Adaptive.play]
    have step := ih fit.2 h ((Adaptive.gate op h).act u)
    rw [Gate.preserve] at step
    exact step
  | see bs lab next ih =>
    rw [monitor,Adaptive.play]
    have step := sumLe bs.xs fun j => ih j (fit j) h (part lab j u)
    simp only [scalar,part,Hidden.partition] at step
    exact step
  | attempt m next ih =>
    rw [QuantumForgery.Within] at fit
    cases t with
    | zero => omega
    | succ t =>
      rw [monitor,Adaptive.play]
      let E := energy (coords b) u
      have step (z : Wide.Bundle) (v : Seeds) :
          let a := fresh (marked e s) (request d m) z v h
          Adaptive.play (fresh (marked e s))
            (routeLabel (fun o => monitor d (next o)) a.1) a.2 u ≤
          E * hitBit e v + Nat.cast t * badMean e * E := by
        dsimp only [fresh,send,marked,hitBit]
        split
        · simp only [routeLabel,alarmLabel,stopEq,if_true,Semiring.mul_one]
          have pos := nn u t
          unfold E
          grind
        · simp only [routeLabel,ordinaryLabel,Semiring.mul_zero,AddCommMonoid.zero_add]
          exact ih _ (fit.2 _) _ u
      have bound := avgLe Wide.bundles.xs fun z => avgLe seeds.xs (step z)
      rw [avgAdd seeds.xs] at bound
      simp only [avgConst _ seedCount,avgMul,avgConst _ Wide.nonempty] at bound
      refine Preorder.le_trans bound ?_
      rw [Semiring.natCast_succ]
      unfold badMean E
      grind

variable (rule : Matrix → Scheme) (digestAt : Matrix → DigestFn)
variable (tree : Matrix → SearchQ b R) (u : Matrix → I → R)

def cost (a : Matrix) := avg tables.xs fun h =>
  overflow e (rule a) (digestAt a) (tree a) h (u a)

theorem alarmBound (hq : q ≤ 2^125) (ht : t ≤ 2^104)
    (points : ∀ a, (rule a).point = Wide.point a)
    (fit : ∀ a, QuantumForgery.Within q t (tree a))
    (norm : ∀ a, energy (coords b) (u a) = 1) :
    avg setups.xs (cost e rule digestAt tree u) ≤
      Nat.cast t * badMean e + (Nat.cast (2^918 : Nat) : R)⁻¹ := by
  let S : R := Nat.cast Adaptive.scale
  let X : R := 8 * S^2 * (Nat.cast (Adaptive.limit+1) : R)^2
  have step (a : Matrix) :
      S * (cost e rule digestAt tree u a - Nat.cast t * badMean e) ≤
      Nat.cast (2^104 : Nat) * (1 + rate (Wide.peak a) * X) := by
    have atoms : ∀ m, Atom Wide.bundles.xs ((rule a).point m) (Wide.peak a) := by
      rw [points]; exact Wide.atoms a
    have f : FitsQ (Adaptive.limit+1) 1 (2^104) (monitor (digestAt a) (tree a)) :=
      monitorFits _ _ (fit a) (by unfold Adaptive.limit; omega) ht
    have shift := adaptive (marked e (rule a)) (Wide.peak a) atoms S (natPos _) _
      f (by decide) (fun _ => u a)
    have init := startCharge b (Adaptive.limit+1) (by omega) S (Wide.peak a) (u a)
      (by rw [norm a]; exact Preorder.le_refl _)
    have upper := avgLe tables.xs fun h =>
      freshOverflow e (rule a) (digestAt a) (tree a) (fit a) h (u a)
    rw [norm a,Semiring.mul_one,avgConst _ oracleCount] at upper
    simp only [scoreQ,monitorEq] at shift
    refine Preorder.le_trans ?_ (Preorder.le_trans shift
      (OrderedRing.mul_le_mul_of_nonneg_left init (natPos _)))
    apply OrderedRing.mul_le_mul_of_nonneg_left _ (natPos _)
    unfold cost
    exact subtract upper
  have h := avgLe setups.xs step
  rw [avgMul,avgSub,avgConst _ setupCount,avgMul,avgAdd,avgConst _ setupCount,turn] at h
  have hx : 0 ≤ X := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
    (by grind) OrderedRing.sq_nonneg) OrderedRing.sq_nonneg
  apply toAdd
  apply Adaptive.allocate
  refine Preorder.le_trans h ?_
  exact OrderedRing.mul_le_mul_of_nonneg_left
    (OrderedAdd.add_le_add (Preorder.le_refl _) (OrderedRing.mul_le_mul_of_nonneg_left
      averageRate hx)) (natPos _)
where
  turn (xs : List Matrix) (r : Matrix → R) (v : R) :
      avg xs (fun i => r i * v) = v * avg xs r := by
    rw [← avgMul]
    apply congrArg (avg xs)
    funext i
    exact CommSemiring.mul_comm _ _
  subtract {x y z : R} (h : y ≤ z) : x-z ≤ x-y := by grind
  toAdd {x y z : R} (h : x-y ≤ z) : x ≤ y+z := by grind

#print axioms freshOverflow
#print axioms alarmBound
end
end LatticePost.Stream
