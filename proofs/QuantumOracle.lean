import HiddenWeights
import Space
import LatticePost

/-!
Finite coordinates over ordered scalars. Split complex coordinates into
two real coordinates when interpreting this model. Each call has a common
mixing gate followed by an involutive basis permutation preserving an
address. In particular a controlled XOR response is of this form.
-/
namespace LatticePost.Hidden
open Lean.Grind PointMass Classical
noncomputable section
attribute [local instance] Semiring.natCast
variable {R V X I : Type} {n m : Nat} [CommRing R] [LinearOrder R] [OrderedRing R]

section
omit [LinearOrder R] [OrderedRing R]

theorem oneAddress (xs : Space X n) (a : X) (z : R) :
    sum xs.xs (fun x => if a = x then z else 0) = z := by
  suffices ∀ ys : List X, ys.Nodup →
      sum ys (fun x => if a = x then z else 0) = if a ∈ ys then z else 0 by
    rw [this xs.xs xs.once,if_pos (xs.all a)]
  intro ys
  induction ys with
  | nil => simp [sum]
  | cons y ys ih =>
    intro h
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    change (if a = y then z else 0) + sum ys _ = _
    simp only [ih nd,List.mem_cons]
    grind

private theorem exchange (xs : List X) (ys : List I) (f : X → I → R) :
    sum xs (fun x => sum ys (f x)) = sum ys (fun i => sum xs (fun x => f x i)) := by
  induction ys with
  | nil => exact sumZero xs
  | cons y ys ih =>
    change sum xs (fun x => f x y + sum ys (f x)) = sum xs _ + sum ys _
    rw [sumAdd,ih]

private theorem permSum {xs ys : List I} (p : xs.Perm ys) (f : I → R) :
    sum xs f = sum ys f := by
  unfold sum
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.foldr_cons,ih]
  | swap => simp only [List.map_cons,List.foldr_cons]; grind
  | trans _ _ ih jh => exact ih.trans jh

theorem negSum (xs : List I) (f : I → R) :
    sum xs (fun i => -f i) = -sum xs f := by
  unfold sum
  induction xs with
  | nil => simp only [List.map_nil,List.foldr_nil]; grind
  | cons _ _ ih => simp only [List.map_cons,List.foldr_cons,ih]; grind
end

variable (b : Space I n)

def coords (b : Space I n) : Geometry R (I → R) where
  ip v w := sum b.xs (fun i => v i * w i)
  opposite v i := -v i
  flip := by
    intro v w
    rw [← negSum]
    apply congrArg (sum b.xs)
    funext i
    grind
  same := by
    intro v
    apply congrArg (sum b.xs)
    funext i
    grind
  dist := by
    intro v w
    have h := sumLe b.xs (a := fun i => v i*w i + v i*w i)
      (b := fun i => v i*v i + w i*w i)
      (by intro i; have : 0 ≤ (v i - w i)^2 := OrderedRing.sq_nonneg; grind)
    rw [sumAdd,sumAdd] at h
    grind

def project (p : I → Prop) (v : I → R) (i : I) := if p i then v i else 0

theorem splitEnergy (p : I → Prop) (v : I → R) :
    energy (coords b) (project p v) + energy (coords b) (project (fun i => ¬p i) v) =
    energy (coords b) v := by
  simp only [energy,coords,← sumAdd]
  apply congrArg (sum b.xs)
  funext i
  unfold project
  grind

theorem contract (p : I → Prop) (v : I → R) :
    energy (coords b) (project p v) ≤ energy (coords b) v := by
  apply sumLe b.xs
  intro i
  unfold project
  split
  · exact Preorder.le_refl _
  · have : 0 ≤ (v i)^2 := OrderedRing.sq_nonneg
    grind

def test (p : I → Prop) : Op (coords (R := R) b) where
  act := project p
  back := project p
  adj := by
    intro v w
    apply congrArg (sum b.xs)
    funext i
    unfold project
    grind
  forward := contract b p
  reverse := contract b p

theorem partition (xs : Space X m) (addr : I → X) (v : I → R) :
    sum xs.xs (fun x => energy (coords b) (project (fun i => addr i = x) v)) =
      energy (coords b) v := by
  simp only [energy,coords]
  rw [exchange]
  apply congrArg (sum b.xs)
  funext i
  refine Eq.trans ?_ (oneAddress xs (addr i) (v i*v i))
  apply congrArg (sum xs.xs)
  funext x
  unfold project
  grind

structure Gate (g : Geometry R V) extends Op g where
  preserve : ∀ v, energy g (act v) = energy g v

variable {g : Geometry R V}

def Gate.after (a c : Gate g) : Gate g where
  act v := a.act (c.act v)
  back v := c.back (a.back v)
  adj := by intro v w; rw [a.adj,c.adj]
  forward v := Preorder.le_trans (a.forward _) (c.forward v)
  reverse v := Preorder.le_trans (c.reverse _) (a.reverse v)
  preserve := by intro v; rw [a.preserve,c.preserve]

structure Call (addr : I → X) where
  perm : I → I
  twice : ∀ i, perm (perm i) = i
  fixed : ∀ i, addr (perm i) = addr i

variable {addr : I → X}

theorem rewire (c : Call addr) (v w : I → R) :
    (coords b).ip (v ∘ c.perm) (w ∘ c.perm) = (coords b).ip v w := by
  have h := permSum (permute c.perm c.perm c.twice c.twice b.xs b.once b.all)
    (fun i => v i * w i)
  simp only [sum,List.map_map] at h
  exact h

def oracle (c : Call addr) : Gate (coords (R := R) b) where
  act v := v ∘ c.perm
  back v := v ∘ c.perm
  adj := by
    intro v w
    have eq : (v ∘ c.perm) ∘ c.perm = v := by funext i; simp [c.twice]
    exact (congrArg (fun t => (coords b).ip t (w ∘ c.perm)) eq.symm).trans
      (rewire b c _ _)
  forward v := by unfold energy; rw [rewire]; exact Preorder.le_refl _
  reverse v := by unfold energy; rw [rewire]; exact Preorder.le_refl _
  preserve v := rewire b c v v

structure Query (b : Space I n) (R X : Type) [CommRing R] [LinearOrder R] [OrderedRing R] where
  mix : Gate (coords (R := R) b)
  undo : ∀ v, mix.act (mix.back v) = v
  address : I → X
  ordinary : Call address
  alternate : X → Call address
  agree : ∀ x i, address i ≠ x → (alternate x).perm i = ordinary.perm i

variable {b}

def slot (xs : Space X m) (q : Query b R X) : Slot (coords (R := R) b) xs.xs where
  base := ((oracle b q.ordinary).after q.mix).toOp
  change x := ((oracle b (q.alternate x)).after q.mix).toOp
  src x w := q.mix.back (project (fun i => q.address i = x) (q.mix.act w))
  dst x v := project (fun i => q.address i = x) v
  srcSum := by
    intro v
    refine Preorder.le_trans (sumLe xs.xs (fun x => q.mix.reverse (project (fun i => q.address i = x) (q.mix.act v)))) ?_
    rw [partition b xs q.address, q.mix.preserve]
    exact Preorder.le_refl _
  dstSum := by intro v; rw [partition b xs q.address]; exact Preorder.le_refl _
  shrink x v := contract b _ v
  idem := by intro x v; funext i; unfold project; grind
  support := by
    intro x v w
    simp only [Gate.after,oracle,q.undo,coords,Function.comp_apply]
    suffices ∀ a b c d : R, a + d = c + b → a - b = c - d by
      apply this
      rw [← sumAdd,← sumAdd]
      apply congrArg (sum b.xs)
      funext i
      simp only [project,Call.fixed]
      by_cases h : q.address i = x
      · simp only [if_pos h]
      · rw [if_neg h,q.agree x i h]
        grind
    intros
    grind

variable (xs : Space X m) (u : I → R) (qs : List (Query b R X))

theorem sameEnergy (x : X) :
    energy (coords b) (refRun u (qs.map (slot xs))) =
      energy (coords b) (altRun u x (qs.map (slot xs))) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons,refRun,altRun]
    exact (((oracle b q.ordinary).after q.mix).preserve _).trans
      (ih.trans (((oracle b (q.alternate x)).after q.mix).preserve _).symm)

def bias (p : I → Prop) (x : X) :=
  probability (test b p) (refRun u (qs.map (slot xs))) -
  probability (test b p) (altRun u x (qs.map (slot xs)))

theorem complement (p : I → Prop) (x : X) :
    bias xs u qs (fun i => ¬p i) x = -bias xs u qs p x := by
  have h := splitEnergy b p (refRun u (qs.map (slot xs)))
  have k := splitEnergy b p (altRun u x (qs.map (slot xs)))
  rw [sameEnergy xs u qs x] at h
  simp only [bias,probability,test]
  grind

theorem twoSided (ok : energy (coords b) u ≤ 1) (p : I → Prop)
    (w : X → R) (top : R) (pos : 0 ≤ top) (bounds : ∀ x, 0 ≤ w x ∧ w x ≤ top) :
    let d := sum xs.xs (fun x => w x * bias xs u qs p x)
    let cost := top * (4 * (Nat.cast qs.length : R)^2)
    d ≤ cost ∧ -d ≤ cost := by
  have upper (f : I → Prop) :
      sum xs.xs (fun x => w x * bias xs u qs f x) ≤ top * (4 * (Nat.cast qs.length : R)^2) := by
    have h := weighted u ok (qs.map (slot xs)) (test b f) w top pos bounds
    rw [List.length_map] at h
    exact h
  refine ⟨upper p,?_⟩
  dsimp only
  rw [← negSum]
  refine Preorder.le_trans (sumLe xs.xs ?_) (upper (fun i => ¬p i))
  intro x
  rw [complement]
  grind

#print axioms slot
#print axioms complement
#print axioms twoSided
end
end LatticePost.Hidden
