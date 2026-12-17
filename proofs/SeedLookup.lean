import SeedMoment

/-! A single coherent read may change only on one address block.
    Distinct blocks give orthogonal corrections even on a measured path. -/
namespace LatticePost.Seeded
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
noncomputable section
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

structure Block (I X : Type) where
  addr : I → X
  plain : Call addr
  alt : X → Call addr
  off : ∀ x i, addr i ≠ x → (alt x).perm i = plain.perm i

variable (xs : Space X m) (b : Space I n) (r : Block I X)
  (u : I → R) (v : X → I → R)

def Block.pick (r : Block I X) : Call r.addr where
  perm i := (r.alt (r.addr i)).perm i
  fixed i := (r.alt _).fixed i
  twice := by intro i; rw [(r.alt _).fixed i,Call.twice]

def diagonal (i : I) := v (r.addr i) i

theorem onBlock (j : Nat) :
    weight b j (fun i => u i - diagonal r v i) ≤ single xs b j u v := by
  unfold single weight
  let d := fun i => u i - diagonal r v i
  have eq (x : X) : part r.addr x d = part r.addr x (fun i => u i - v x i) := by
    funext i
    by_cases e : r.addr i = x <;> simp [d,diagonal,part,project,e]
  rw [scalar]
  apply OrderedRing.mul_le_mul_of_nonneg_left _ (nonnegInv j)
  have splitD : (sum xs.xs fun x => energy (coords b) (part r.addr x d)) =
      energy (coords b) d := partition _ _ _ _
  change energy (coords b) d ≤ _
  rw [← splitD]
  apply sumLe
  intro x
  rw [eq]
  exact contract _ _ _

theorem diagCost (j : Nat) (ok : j = 0 → ∀ x, v x = u) :
    2 * weight b (2*j+1) (diagonal r v) ≤ single xs b j u v + 2 * energy (coords b) u := by
  refine Preorder.le_trans ?_ (OrderedAdd.add_le_add (onBlock xs b r u v j)
    (Preorder.le_refl _))
  simp only [weightSum,energy,coords,← scalar,← sumAdd]
  apply sumLe
  intro i
  exact byOne j _ _ (by intro z; simp only [diagonal,ok z])

theorem oneChange (x : X) :
    energy (coords b) (fun i => u (r.plain.perm i) - u ((r.alt x).perm i)) ≤
      4 * energy (coords b) (part r.addr x u) := by
  let d := part r.addr x u
  have e : (fun i => u (r.plain.perm i) - u ((r.alt x).perm i)) =
      (fun i => d (r.plain.perm i) - d ((r.alt x).perm i)) := by
    funext i
    by_cases h : r.addr i = x <;>
      simp only [d,part,project,Call.fixed,ite_true,ite_false,h] <;> try rfl
    rw [r.off _ _ h]
    grind
  rw [e]
  have h := localDistance b ((oracle (R := R) b r.plain).act d)
    ((oracle b (r.alt x)).act d) (by rw [Gate.preserve,Gate.preserve])
  rw [Gate.preserve] at h
  exact h

theorem singleStep (j : Nat) (ok : j = 0 → ∀ x, v x = u) :
    single xs b (j+1) (u ∘ r.plain.perm) (fun x => v x ∘ (r.alt x).perm) ≤
      single xs b j u v + 4 * energy (coords b) u := by
  have bound (x : X) :
      weight b (j+1) (fun i => u (r.plain.perm i) - v x ((r.alt x).perm i)) ≤
      weight b j (fun i => u i - v x i) + 4 * energy (coords b) (part r.addr x u) := by
    let a := fun i => u i - v x i
    let d := fun i => u (r.plain.perm i) - u ((r.alt x).perm i)
    have eq : (fun i => u (r.plain.perm i) - v x ((r.alt x).perm i)) =
        fun i => (a ∘ (r.alt x).perm) i + d i := by funext i; simp only [a,d,Function.comp_apply]; grind
    rw [eq]
    refine Preorder.le_trans (addWeight b j 1 _ _ ?_ (by decide)) ?_
    · intro z i; simp [a,ok z,AddCommGroup.sub_self]
    · have h : weight b j (a ∘ (r.alt x).perm) = weight b j a := by
        unfold weight energy; rw [rewire]
      rw [h]
      apply OrderedAdd.add_le_add (Preorder.le_refl _)
      have inv := cancelInv (R := R) 1 (by decide)
      rw [Semiring.natCast_one,Semiring.mul_one] at inv
      rw [weight,Semiring.natCast_one,inv,Semiring.one_mul]
      exact oneChange b r u x
  have h := sumLe xs.xs bound
  rw [sumAdd,scalar] at h
  simp only [part,partition] at h
  exact h

omit [LinearOrder R] [OrderedRing R] in
theorem driftStep :
    drift xs (u ∘ r.plain.perm) (fun x => v x ∘ (r.alt x).perm) =
    fun i => drift xs u v (r.plain.perm i) +
      (diagonal r v (r.plain.perm i) - diagonal r v (r.pick.perm i)) := by
  funext i
  simp only [diagonal,Block.pick,Call.fixed,drift,Function.comp_apply]
  rw [← oneAddress xs (r.addr i) (v (r.addr i) (r.plain.perm i) -
    v (r.addr i) ((r.alt (r.addr i)).perm i)),← sumAdd]
  apply congrArg (sum xs.xs)
  funext x
  by_cases e : r.addr i = x
  · rw [if_pos e,e]; grind
  · rw [if_neg e,r.off _ _ e]; grind

theorem jointStep (j : Nat) (ok : j = 0 → ∀ x, v x = u) :
    joint xs b (j+1) (u ∘ r.plain.perm) (fun x => v x ∘ (r.alt x).perm) ≤
      joint xs b j u v + (single xs b j u v + 2 * energy (coords b) u) := by
  unfold joint
  rw [driftStep,show 2*(j+1)^2 = 2*j^2 + ((2*j+1)+(2*j+1)) by grind]
  refine Preorder.le_trans (addWeight b (2*j^2) _ _ _ ?_ (by omega)) ?_
  · intro z i
    have h : j = 0 := by
      by_cases e : j = 0
      · exact e
      · have := Nat.pow_pos (n := 2) (show 0 < j by omega); omega
    simp only [drift,ok h,AddCommGroup.sub_self,sumZero]
  · have same (t : Nat) (c : Call r.addr) (w : I → R) :
        weight b t (fun i => w (c.perm i)) = weight b t w := by
      change weight b t (w ∘ c.perm) = _
      unfold weight energy; rw [rewire]
    rw [same _ r.plain (drift xs u v)]
    apply OrderedAdd.add_le_add (Preorder.le_refl _)
    refine Preorder.le_trans (diffWeight b (2*j+1) _ _) ?_
    rw [same _ r.plain (diagonal r v),same _ r.pick (diagonal r v)]
    have h := diagCost xs b r u v j ok
    grind

theorem step {k j : Nat} (lt : j < k) (ok : j = 0 → ∀ x, v x = u) :
    reserve xs b k (j+1) (u ∘ r.plain.perm) (fun x => v x ∘ (r.alt x).perm) ≤
    reserve xs b k j u v := by
  have h := jointStep xs b r u v j ok
  have t := OrderedRing.mul_le_mul_of_nonneg_left (singleStep xs b r u v j ok)
    (natPos (k-(j+1)))
  have e : energy (coords b) (u ∘ r.plain.perm) = energy (coords b) u := rewire _ _ _ _
  unfold reserve
  rw [e,show k-j = k-(j+1)+1 by omega,Semiring.natCast_succ]
  grind

#print axioms singleStep
#print axioms jointStep
#print axioms step
end
end LatticePost.Seeded
