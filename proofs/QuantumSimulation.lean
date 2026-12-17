import QuantumAdaptive

/-! Two-sided signing simulation for the expanded-key quantum-query game. -/
namespace LatticePost.Adaptive
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform
noncomputable section
attribute [local instance] Semiring.natCast
variable {R I X Y : Type} {n k : Nat} [CommRing R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n} {N c t : Nat}

def opposite : PlayQ b R → PlayQ b R
  | .stop e => .stop ⟨e.no,e.yes,fun u => by rw [AddCommMonoid.add_comm,e.split]⟩
  | .read r next => .read r (opposite next)
  | .see bs lab next => .see bs lab (fun j => opposite (next j))
  | .sign m next => .sign m (fun o => opposite (next o))

theorem oppositeFits (tree : PlayQ b R) (fit : FitsQ N c t tree) : FitsQ N c t (opposite tree) := by
  induction tree generalizing c t with
  | stop => exact fit
  | read _ _ ih => exact ⟨fit.1,ih fit.2⟩
  | see _ _ _ ih => exact ⟨fit.1,fun j => ih j (fit.2 j)⟩
  | sign _ _ ih => exact ⟨fit.1,fit.2.1,fun o => ih o (fit.2.2 o)⟩

variable [Fractions R]

theorem splitPlay (act : Wide.Action) (tree : PlayQ b R) (h : Oracle) (u : I → R) :
    play act tree h u + play act (opposite tree) h u = energy (coords b) u := by
  induction tree generalizing h u with
  | stop e => exact e.split u
  | read r next ih =>
    rw [opposite,play,play,ih,Gate.preserve]
  | see bs lab next ih =>
    rw [opposite,play,play,← sumAdd]
    simp only [ih,part,partition]
  | sign m next ih =>
    rw [opposite,play,play,← avgAdd]
    simp only [← avgAdd,ih,avgConst _ seedCount,avgConst _ Wide.nonempty]

def experiment (act : Matrix → Wide.Action) (tree : Matrix → PlayQ b R) (u : Matrix → I → R) :=
  avg setups.xs fun a => scoreQ (act a) (tree a) (fun _ => u a)

theorem splitExperiment (act : Matrix → Wide.Action) (tree : Matrix → PlayQ b R)
    (u : Matrix → I → R) :
    experiment act tree u + experiment act (fun a => opposite (tree a)) u =
      avg setups.xs (fun a => energy (coords b) (u a)) := by
  simp only [experiment,scoreQ,← avgAdd,splitPlay,avgConst _ oracleCount]

omit [Fractions R] [LinearOrder R] [OrderedRing R] in
private theorem castSum (xs : List X) (f : X → Nat) :
    sum xs (fun x => (Nat.cast (f x) : R)) = Nat.cast (total xs f) := by
  induction xs with
  | nil => rw [total,Semiring.natCast_zero]; rfl
  | cons x xs ih =>
    change Nat.cast (f x) + sum xs _ = _
    rw [ih,total,Semiring.natCast_add]

private theorem ratios {x m d k : Nat} (hm : 0 < m) (hd : 0 < d) (hk : 0 < k)
    (h : x*k < m*d) :
    Fractions.inv m * (Fractions.inv d * (Nat.cast x : R)) ≤ Fractions.inv k := by
  have le := natLe (R := R) (Nat.le_of_lt h)
  rw [Semiring.natCast_mul,Semiring.natCast_mul] at le
  have z := OrderedRing.mul_le_mul_of_nonneg_left le
    (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Fractions.pos m) (Fractions.pos d)) (Fractions.pos k))
  have left (a b c t v : R) : a*b*c*(t*v) = (c*v)*(a*(b*t)) := by grind
  have right (a b c r s : R) : a*b*c*(r*s) = (a*r)*(b*s)*c := by grind
  rw [left,right (Fractions.inv m) (Fractions.inv d) (Fractions.inv k) (Nat.cast m) (Nat.cast d),
      Fractions.cancel _ hk,Fractions.cancel _ hm,Fractions.cancel _ hd,
      Semiring.one_mul,Semiring.one_mul,Semiring.one_mul] at z
  exact z

set_option exponentiation.threshold 8000 in
theorem averageRate :
    avg setups.xs (fun a => (rate (Wide.peak a) : R)) ≤ Fractions.inv (2^2301) := by
  unfold avg rate
  rw [scalar,castSum]
  exact ratios setupCount Wide.nonempty (Nat.pow_pos (by decide)) Wide.averagePeak

def actual (sk : Matrix → Secrets) (f : Matrix → Expand) (a : Matrix) : Wide.Action :=
  real (Wide.honest a (sk a) (f a))

def ideal (key : Matrix → Full) (f : Matrix → Expand) (a : Matrix) : Wide.Action :=
  Wide.simulated a (key a) (f a)

def relationKey (sk : Matrix → Secrets) (a : Matrix) := relation a (sk a)

def allowance (N t : Nat) (s : R) :=
  Nat.cast t * (1 + (8 * s^2 * (Nat.cast (N+1) : R)^2) * Fractions.inv (2^2301))

theorem originalBound (sk : Matrix → Secrets) (f : Matrix → Expand)
    (tree : Matrix → PlayQ b R) (fit : ∀ a, FitsQ (N+1) 1 t (tree a))
    (u : Matrix → I → R) (norm : ∀ a, energy (coords b) (u a) ≤ 1) (s : R) (hs : 0 ≤ s) :
    s * (experiment (actual sk f) tree u - experiment (ideal (relationKey sk) f) tree u) ≤
      allowance N t s := by
  have h := avgLe setups.xs (fun a => fixedMatrix a (sk a) (f a) s hs (tree a) (fit a) (u a) (norm a))
  let x := 8 * s^2 * (Nat.cast (N+1) : R)^2
  have turn {X : Type} (xs : List X) (r : X → R) (v : R) :
      avg xs (fun i => r i * v) = v * avg xs r := by
    rw [← avgMul]
    apply congrArg (avg xs)
    funext i
    exact CommSemiring.mul_comm _ _
  rw [avgMul,avgSub,avgMul,avgAdd,avgConst _ setupCount,turn] at h
  have hx : 0 ≤ x := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
    (by grind) OrderedRing.sq_nonneg) OrderedRing.sq_nonneg
  refine Preorder.le_trans h ?_
  exact OrderedRing.mul_le_mul_of_nonneg_left
    (OrderedAdd.add_le_add (Preorder.le_refl _) (OrderedRing.mul_le_mul_of_nonneg_left
      averageRate hx)) (natPos _)

/-- T = t is the total attempt limit and N bounds external reads plus
    attempts on every path. The only secret-dependent input to the ideal
    signing algorithm is the full, unrounded public relation. -/
theorem simulation (sk : Matrix → Secrets) (f : Matrix → Expand)
    (tree : Matrix → PlayQ b R) (fit : ∀ a, FitsQ (N+1) 1 t (tree a))
    (u : Matrix → I → R) (norm : ∀ a, energy (coords b) (u a) ≤ 1) (s : R) (hs : 0 ≤ s) :
    let a := experiment (actual sk f) tree u
    let z := experiment (ideal (relationKey sk) f) tree u
    s * (a-z) ≤ allowance N t s ∧ s * (z-a) ≤ allowance N t s := by
  refine ⟨originalBound sk f tree fit u norm s hs,?_⟩
  have a := splitExperiment (actual sk f) tree u
  have z := splitExperiment (ideal (relationKey sk) f) tree u
  have equal {x y v w o : R} (h : x+y = o) (g : v+w = o) : v-x = y-w := by grind
  rw [equal a z]
  exact originalBound sk f _ (fun i => oppositeFits _ (fit i)) u norm s hs

#print axioms splitExperiment
#print axioms averageRate
#print axioms simulation
end
end LatticePost.Adaptive
