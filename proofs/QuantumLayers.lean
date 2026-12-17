import QuantumPotential

/-! The effects of a coherent oracle read and a measured signing read. -/
namespace LatticePost.Adaptive
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform
noncomputable section
attribute [local instance] Semiring.natCast
variable {R I X Y : Type} {n k : Nat} [CommRing R] [LinearOrder R] [OrderedRing R]

variable {b : Space I n}
abbrev Reader (b : Space I n) (R : Type) [CommRing R] [LinearOrder R] [OrderedRing R] :=
  Read b R Input Seeds

def gate (r : Reader b R) (h : Oracle) : Gate (coords (R := R) b) :=
  (oracle b (lookup r h)).after r.mix

def Near (h : Oracle) (g : Input → Oracle) : Prop :=
  ∀ x i, i ≠ x → g x i = h i

theorem readChange (r : Reader b R) (h : Oracle) (g : Input → Oracle)
    (near : Near h g) (x : Input) (u : I → R) :
    sep b ((gate r h).act u) ((gate r (g x)).act u) ≤
      4 * energy (coords b) (part r.address x (r.mix.act u)) := by
  let a := (gate r h).act u
  let w := (gate r (g x)).act u
  let z := part r.address x (r.mix.act u)
  have block (o : Oracle) : part r.address x ((gate r o).act u) =
      (oracle b (lookup r o)).act z := by
    funext i
    simp only [part,project,gate,Gate.after,oracle,z,Function.comp_apply,(lookup r o).fixed]
  have eq : sep b a w = sep b (part r.address x a) (part r.address x w) := by
    unfold sep
    apply congrArg (energy (coords b))
    funext i
    by_cases e : r.address i = x
    · simp only [part,project,if_pos e]
    · simp only [part,project,if_neg e,a,w,gate,Gate.after,oracle,Function.comp_apply,lookup,
        near x (r.address i) e]
      grind
  change sep b a w ≤ _
  rw [eq]
  unfold a w
  rw [block,block]
  exact Preorder.le_trans (localDistance b _ _ (by rw [Gate.preserve,Gate.preserve]))
    (by rw [Gate.preserve]; exact Preorder.le_refl _)

variable [Fractions R]

theorem readBudget (N c : Nat) (pos : 0 < c) (r : Reader b R) (h : Oracle)
    (g : Input → Oracle) (near : Near h g) (u : I → R) (v : Input → I → R) :
    budget b N (c+1) ((gate r h).act u) (fun x => (gate r (g x)).act (v x)) ≤
      budget b N c u v := by
  unfold budget
  rw [Gate.preserve]
  apply roomStep pos
  let t := (Nat.cast c : R)
  have step (x : Input) :
      t * sep b ((gate r h).act u) ((gate r (g x)).act (v x)) ≤
        (t+1) * sep b u (v x) + t*(t+1) *
          (4 * energy (coords b) (part r.address x (r.mix.act u))) := by
    have a := triangle b ((gate r h).act u) ((gate r (g x)).act u) ((gate r (g x)).act (v x)) t
    rw [isometry] at a
    have p : 0 ≤ t := natPos _
    exact Preorder.le_trans a (OrderedAdd.add_le_add (Preorder.le_refl _)
      (OrderedRing.mul_le_mul_of_nonneg_left (readChange r h g near x u)
        (OrderedRing.mul_nonneg p (by grind))))
  have result := sumLe addresses.xs step
  simp only [sumAdd,scalar,part,partition,r.mix.preserve] at result
  unfold spread
  unfold t at result
  exact Preorder.le_trans result (by grind)

omit [Fractions R] in
theorem energyZero : energy (coords b) (fun _ => (0:R)) = 0 := by
  simp only [energy,coords,Semiring.zero_mul,sumZero]

def select (a j : X) (u : I → R) := if a = j then u else fun _ => 0

omit [Fractions R] in
theorem selectEnergy (b : Space I n) (xs : Space X k) (a : X) (u : I → R) :
    sum xs.xs (fun j => energy (coords b) (select a j u)) = energy (coords b) u := by
  refine Eq.trans ?_ (oneAddress xs a _)
  apply congrArg (sum xs.xs)
  funext j
  unfold select
  split
  · rfl
  · exact energyZero

omit [Fractions R] in
theorem selectDistance (b : Space I n) (xs : Space X k) (a z : X) (u w : I → R) :
    sum xs.xs (fun j => sep b (select a j u) (select z j w)) =
      if a = z then sep b u w else energy (coords b) u + energy (coords b) w := by
  have zero : sep b (fun _ => (0:R)) (fun _ => 0) = 0 := by
    simp only [sep,AddCommGroup.sub_self,energyZero]
  by_cases e : a = z
  · subst z
    rw [if_pos rfl]
    refine Eq.trans ?_ (oneAddress xs a _)
    apply congrArg (sum xs.xs)
    funext j
    unfold select
    split
    · rfl
    · exact zero
  · rw [if_neg e]
    rw [← oneAddress xs a (energy (coords b) u),← oneAddress xs z (energy (coords b) w),← sumAdd]
    apply congrArg (sum xs.xs)
    funext j
    by_cases ha : a = j <;> by_cases hz : z = j
    · exact False.elim (e (ha.trans hz.symm))
    · simp only [select,if_pos ha,if_neg hz,sep,energy,coords,Semiring.add_zero]
      apply congrArg (sum b.xs)
      funext i
      grind
    · simp only [select,if_neg ha,if_pos hz,sep,energy,coords,show ∀ t : R, 0 + t = t from by intros; grind]
      apply congrArg (sum b.xs)
      funext i
      grind
    · simp only [select,if_neg ha,if_neg hz,zero,show ∀ t : R, 0 + t = t from by intros; grind]

omit [Fractions R] in
theorem selectCost (b : Space I n) (xs : Space X k) (a z : X)
    (u w : I → R) (c : R) (pos : 0 ≤ c) :
    c * sum xs.xs (fun j => sep b (select a j u) (select z j w)) ≤
      (c+1)*sep b u w + 4*c*(c+1)*energy (coords b) u := by
  rw [selectDistance]
  have he := positiveEnergy b u
  have hf := OrderedRing.mul_nonneg pos he
  have hg := OrderedRing.mul_nonneg pos hf
  have hd : 0 ≤ sep b u w := positiveEnergy b _
  split
  · grind
  · have h := triangle b (fun _ => 0) u w c
    have eq (v : I → R) : sep b (fun _ => 0) v = energy (coords b) v := by
      apply congrArg (sum b.xs)
      funext i
      grind
    rw [eq,eq] at h
    grind

def indicator (a j : X) (w : R) := if a = j then w else 0

omit [Fractions R] [LinearOrder R] [OrderedRing R] in
theorem uniqueSum (xs : Space X k) (a : X) (w : R) :
    sum xs.xs (fun j => indicator a j w) = w := oneAddress xs a w

theorem selectBudget (b : Space I n) (N c : Nat) (pos : 0 < c)
    (h : Oracle) (g : Input → Oracle) (near : Near h g)
    (u : I → R) (v : Input → I → R) (i : Input) :
    sum seeds.xs (fun j => budget b N (c+1) (select (h i) j u)
      (fun x => select (g x i) j (v x))) ≤ budget b N c u v := by
  unfold budget spread
  rw [roomAdd,selectEnergy,exchange]
  apply roomStep pos
  let t := (Nat.cast c : R)
  have step (x : Input) :
      t * sum seeds.xs (fun j => sep b (select (h i) j u) (select (g x i) j (v x))) ≤
        (t+1)*sep b u (v x) + indicator i x (4*t*(t+1)*energy (coords b) u) := by
    unfold indicator
    by_cases e : i = x
    · rw [if_pos e]; exact selectCost b _ _ _ _ _ _ (natPos c)
    · rw [if_neg e,near x i e,selectDistance,if_pos rfl]
      have hn : 0 ≤ sep b u (v x) := positiveEnergy b _
      grind
  have result := sumLe addresses.xs step
  rw [scalar,sumAdd,scalar,uniqueSum addresses] at result
  exact result

#print axioms readBudget
#print axioms selectBudget
end
end LatticePost.Adaptive
