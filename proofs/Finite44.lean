import Comparison44

/-! A finite signing buffer can terminate the game without a win. Coupling
    on the same tapes makes this a one-sided comparison without an extra
    tail estimate, even when adaptive requests use coherent hash reads. -/
namespace LatticePost.Sign44.Security
open Lean.Grind PointMass Classical Hidden Coherent
open Adaptive (avg avgAdd avgSub avgConst avgLe avgSwap avgMul)
noncomputable section
set_option exponentiation.threshold 48000
attribute [local instance] Semiring.natCast
variable {R I : Type} {n : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}


theorem tradeLaw (i : Profile) (test : Option (Mask (source i)) → R) :
    avg maskTapes.xs (fun x => test (sampleWords i x)) =
    avg maskTapes.xs (fun x => avg bundles.xs (fun d =>
      test (if Stream.enough (maskWord i) 1024 x then some (d i) else none))) := by
  let wt := fun p : RandomMask × Bundle =>
    test (if Stream.enough (maskWord i) 1024 p.1 then some (p.2 i) else none)
  have perm := Adaptive.rearrange maskTapes bundles wt (trade i) (trade i)
    (undoTrade i) (undoTrade i)
  refine Eq.trans ?_ perm
  apply congrArg (avg maskTapes.xs)
  funext x
  refine Eq.trans (avgConst _ nonempty _).symm ?_
  apply congrArg (avg bundles.xs)
  funext d
  simp only [wt,enoughTrade,sampleWordsEq i x d]

def agrees (g : Expansion) (f : Expand) := ∀ v c, g v = some c → f v = c

/-- This holds pointwise in the challenge table, with any nonnegative
    continuation. A rejected attempt may still lead to eventual success. -/
theorem oneStep (a : Matrix) (sk : Secrets) (g : Expansion) (f : Expand)
    (ok : agrees g f) (m : Msg) (h : Oracle) (test : Option Signature → R)
    (pos : ∀ o, 0 ≤ test o) :
    (avg maskTapes.xs fun x => ((run a sk g m h x).map test).getD 0) ≤
    avg bundles.xs (fun z => test (lookup a sk f m h z)) := by
  let payout (z : Option (Mask (source m.idx))) : R :=
    ((z.bind fun y =>
      let v := h (m.mu,encode (image a (draw m.lo y)))
      report g v (check (w := width m.idx) a sk (Sign44.extend g) m.lo y v)).map test).getD 0
  change (avg maskTapes.xs fun x => payout (sampleWords m.idx x)) ≤ _
  rw [tradeLaw,← avgConst _ maskPos (avg bundles.xs _)]
  apply avgLe; intro x
  apply avgLe; intro d
  let v := h (point a m d)
  split
  · change ((report g v (check a sk (Sign44.extend g) m.lo (d m.idx) v)).map test).getD 0 ≤ _
    cases e : g v with
    | none =>
      simp only [report,e,Option.isSome_none,Bool.false_eq_true,if_false,
        Option.map_none,Option.getD_none]
      exact pos _
    | some c =>
      have cell : Sign44.extend g v = f v := by simp [Sign44.extend,e,ok v c e]
      have same : check a sk (Sign44.extend g) m.lo (d m.idx) v = lookup a sk f m h d := by
        change _ = check a sk f m.lo (d m.idx) v
        simp only [check,cell]
      simp only [report,e,Option.isSome_some,if_true,same,Option.map_some,Option.getD_some,
        Preorder.le_refl]
  · exact pos _

variable (ctx : Context) (sk : Secrets) (g : Expansion)

def finiteGame : Search b R → Log → Oracle → (I → R) → R
  | .stop, _, _, _ => 0
  | .submit e, past, h, u => value (win ctx past h e) (energy (coords b) u)
  | .read r next, past, h, u => finiteGame next past h ((Coherent.gate r h).act u)
  | .see bs lab next, past, h, u =>
      sum bs.xs fun j => finiteGame (next j) past h (part lab j u)
  | .attempt m next, past, h, u =>
      avg maskTapes.xs fun x => ((run ctx.a sk g (askFor ctx m) h x).map
        fun o => finiteGame (next o) (record past m o) h u).getD 0

private theorem nonnegative (tree : Search b R) (past : Log) (h : Oracle) (u : I → R) :
    0 ≤ finiteGame ctx sk g tree past h u := by
  induction tree generalizing past u with
  | stop => exact Preorder.le_refl _
  | submit e =>
    rw [finiteGame,value]
    split
    · exact positiveEnergy _ _
    · exact Preorder.le_refl _
  | read r next ih => exact ih _ _
  | see bs lab next ih => exact Adaptive.sumPos _ _ fun j => ih j _ _
  | attempt m next ih =>
    rw [finiteGame,← Adaptive.avgZero (R := R) maskTapes.xs]
    apply avgLe; intro x
    cases run ctx.a sk g (askFor ctx m) h x with
    | none => simp only [Adaptive.avgZero,Option.map_none,Option.getD_none,Preorder.le_refl]
    | some o => exact ih _ _ _

theorem failClosed (ok : agrees g ctx.f) (tree : Search b R)
    (past : Log) (h : Oracle) (u : I → R) :
    finiteGame ctx sk g tree past h u ≤
    game ctx (ClassicalGame.real (honest ctx.a sk ctx.f)) tree past h u := by
  induction tree generalizing past u with
  | stop => exact Preorder.le_refl _
  | submit e => exact Preorder.le_refl _
  | read r next ih => exact ih _ _
  | see bs lab next ih => exact sumLe _ fun j => ih j _ _
  | attempt m next ih =>
    rw [finiteGame,game]
    refine Preorder.le_trans (oneStep _ _ _ _ ok (askFor ctx m) h
      (fun o => finiteGame ctx sk g (next o) (record past m o) h u)
      (fun o => nonnegative _ _ _ _ _ _ _)) ?_
    apply avgLe; intro d
    simp only [ClassicalGame.real,avgConst _ seedCount]
    exact ih _ _ _

def finiteSuccess (plan : Plan b R) (expansion : Matrix → Public → Expansion) :=
  avg shortKeys.xs fun x => avg setups.xs fun a =>
    let sk := fromTape x
    let p := compress (relation a sk)
    avg tables.xs fun h => finiteGame (plan.ctx a p) sk (expansion a p)
      (plan.strategy a p) [] h (plan.start a p)

theorem finiteLe (plan : Plan b R) (expansion : Matrix → Public → Expansion)
    (ok : ∀ a p, agrees (expansion a p) (plan.expand a p)) :
    finiteSuccess plan expansion ≤ success plan := by
  apply avgLe; intro x
  apply avgLe; intro a
  apply avgLe; intro h
  exact failClosed (plan.ctx a _) _ _ (ok a _) _ _ _ _

theorem finiteComparison (plan : Plan b R) (expansion : Matrix → Public → Expansion)
    (ok : ∀ a p, agrees (expansion a p) (plan.expand a p)) :
    finiteSuccess plan expansion ≤ ordinaryRisk plan + advantage (original plan) +
      advantage (rounded (original plan)) + collisionRisk plan + matrixRisk plan +
      (Nat.cast (2^880 : Nat) : R)⁻¹ := by
  exact Preorder.le_trans (finiteLe plan expansion ok) (strongComparison plan)

#print axioms finiteLe
#print axioms tradeLaw
#print axioms oneStep
#print axioms failClosed
#print axioms finiteComparison
end
end LatticePost.Sign44.Security
