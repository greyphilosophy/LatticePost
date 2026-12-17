import SeedStrategy

/-! The hidden-address bound in the forgery game. Condition on the key
    data and challenge table. Only outside setup reads see the change. -/
namespace LatticePost.Seeded
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

variable (a : Matrix) (p : Ordinary.Public) (f : Expand) (d : DigestFn) (act : Wide.Action)

def miss (w : World) (tree : Tree b R) (past : Issued Frame) (h : Oracle) (u : I → R) :=
  energy (coords b) u - runQ a p f d act (freeze w tree) past h u

theorem missSee (w : World) (ys : Space Y l) (lab : I → Y) (next : Y → Tree b R)
    (past : Issued Frame) (h : Oracle) (u : I → R) :
    miss a p f d act w (.see ys lab next) past h u =
      sum ys.xs fun y => miss a p f d act w (next y) past h (part lab y u) := by
  unfold miss
  rw [freeze,runQ,sumSub]
  simp only [part,Hidden.partition]

theorem missAttempt (w : World) (msg : Frame) (next : Option Signature → Tree b R)
    (past : Issued Frame) (h : Oracle) (u : I → R) :
    miss a p f d act w (.attempt msg next) past h u =
      avg Wide.bundles.xs fun z => avg seeds.xs fun v =>
        let out := act (request d msg) z v h
        miss a p f d act w (next out.1) (record a p f past msg out.1) out.2 u := by
  simp only [miss,freeze,runQ,avgSub,avgConst _ seedCount,avgConst _ Wide.nonempty]

variable (xs : Space X m) (w : World) (z : X → World)

theorem adaptive {k j q t : Nat} (near : ∀ (r : Probe b R) h, Local w z r h)
    (tree : Tree b R) (past : Issued Frame) (h : Oracle) (u : I → R) (v : X → I → R)
    (fit : Fits q t (k-j) tree) (le : j ≤ k) (ok : j = 0 → ∀ x, v x = u) :
    (sum xs.xs fun x => miss a p f d act w tree past h u -
      miss a p f d act (z x) tree past h (v x)) ≤ reserve xs b k j u v := by
  have subZero (x : R) : x - 0 = x := by grind
  induction tree generalizing past h u v j q t with
  | stop =>
    simp only [miss,freeze,runQ,subZero]
    exact finish xs b le u v ok
  | submit msg s =>
    simp only [miss,freeze,runQ,winValue]
    by_cases accepted : (lpCheck a p f d past msg s).accept (h (lpCheck a p f d past msg s).input)
    · simp only [accepted,if_true,AddCommGroup.sub_self,sumZero]
      exact nonnegative _ _ _ _ _ _
    · simp only [if_neg accepted,subZero]
      exact finish xs b le u v ok
  | read r next ih =>
    rw [Fits] at fit
    have hnext := ih past h ((Adaptive.gate r h).act u)
      (fun x => (Adaptive.gate r h).act (v x)) fit.2 le (by intro e x; simp only [ok e])
    rw [common] at hnext
    simp only [miss,freeze,runQ,Gate.preserve] at hnext ⊢
    exact hnext
  | setup r next ih =>
    rw [Fits] at fit
    have lt : j < k := by omega
    have fit' : Fits (q-1) t (k-(j+1)) next := by
      rw [show k-(j+1) = k-j-1 by omega]
      exact fit.2.2
    let g := fun world => Adaptive.gate (lower world r) h
    have hnext := ih past h ((g w).act u) (fun x => (g (z x)).act (v x))
      fit' lt (by intro e; omega)
    have amount : reserve xs b k (j+1) ((g w).act u) (fun x => (g (z x)).act (v x)) ≤
        reserve xs b k j u v := by
      obtain ⟨mix,s,left,right⟩ := near r h
      simp only [g,left,right]
      have hstep := step xs b s (mix.act u) (fun x => mix.act (v x)) lt
        (by intro e x; simp only [ok e])
      rw [common] at hstep
      exact hstep
    have result := Preorder.le_trans hnext amount
    simp only [miss,freeze,runQ,g,Gate.preserve] at result ⊢
    exact result
  | see ys lab next ih =>
    rw [Fits] at fit
    simp only [missSee,← sumSub]
    rw [Hidden.exchange,← Seeded.split xs b j k u v ys lab]
    exact sumLe _ (fun y => ih y _ _ _ _ (fit y) le (by intro e x; simp only [ok e]))
  | attempt msg next ih =>
    rw [Fits] at fit
    simp only [missAttempt,← avgSub]
    rw [← avgSum]
    simp only [← avgSum]
    have each (bundle : Wide.Bundle) (seed : Seeds) :=
      let out := act (request d msg) bundle seed h
      ih out.1 (record a p f past msg out.1) out.2 u v (fit.2 out.1) le ok
    have bound := avgLe Wide.bundles.xs fun bundle => avgLe seeds.xs (each bundle)
    rw [avgConst _ Wide.nonempty,avgConst _ seedCount] at bound
    exact bound

def loss (R : Type) [Field R] (k n : Nat) : R :=
  (Nat.cast n : R)⁻¹ * (4 * (Nat.cast k : R)^2)

theorem shiftMean {k q t : Nat} (near : ∀ (r : Probe b R) h, Local w z r h)
    (tree : Tree b R) (past : Issued Frame) (h : Oracle) (u : I → R)
    (fit : Fits q t k tree) (norm : energy (coords b) u = 1) (pos : 0 < m) :
    (avg xs.xs fun x => runQ a p f d act (freeze (z x) tree) past h u) ≤
      runQ a p f d act (freeze w tree) past h u + loss R k m := by
  have c := adaptive a p f d act xs w z (k := k) (j := 0) near tree past h u
    (fun _ => u) fit (Nat.zero_le _) (fun _ _ => rfl)
  rw [start,norm,Semiring.mul_one] at c
  have gap (a b c : R) : (a-b)-(a-c) = c-b := by grind
  simp only [miss,gap] at c
  have hh := OrderedRing.mul_le_mul_of_nonneg_left c (nonnegInv m)
  have diff : (avg xs.xs fun x => runQ a p f d act (freeze (z x) tree) past h u -
      runQ a p f d act (freeze w tree) past h u) ≤ loss R k m := by
    unfold avg
    rw [xs.size]
    exact hh
  rw [avgSub,avgConst _ (by rw [xs.size]; exact pos)] at diff
  grind

#print axioms adaptive
#print axioms shiftMean
end
end LatticePost.Seeded
