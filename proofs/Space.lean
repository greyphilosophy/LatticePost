import Counts

/-!
Counting by injective projections. A Space lists every possible sample once.
Only the length and enumeration laws are used at cryptographic dimensions.
-/
namespace LatticePost.PointMass
variable {X Y : Type} {n m : Nat}

structure Space (X : Type) (n : Nat) where
  xs : List X
  size : xs.length = n
  once : xs.Nodup
  all : ∀ x, x ∈ xs

def product (a : Space X n) (b : Space Y m) : Space (X × Y) (n*m) where
  xs := a.xs.flatMap fun x => b.xs.map fun y => (x,y)
  size := by
    simp only [List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate_nat, a.size, b.size]
  once := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      apply List.pairwise_map.mpr
      exact b.once.imp (fun ne eq => ne (congrArg Prod.snd eq))
    · apply a.once.imp
      intro x y ne u hu v hv eq
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
      exact ne (congrArg Prod.fst eq)
  all := fun p => List.mem_flatMap.mpr
    ⟨p.1, a.all _, List.mem_map.mpr ⟨p.2, b.all _, rfl⟩⟩

def relabel (a : Space X n) (f : X → Y) (g : Y → X)
    (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y) : Space Y n where
  xs := a.xs.map f
  size := by rw [List.length_map, a.size]
  once := by
    apply List.pairwise_map.mpr
    apply a.once.imp
    intro x y ne eq
    exact ne ((gf x).symm.trans ((congrArg g eq).trans (gf y)))
  all y := List.mem_map.mpr ⟨g y, a.all _, fg y⟩

def digits (n : Nat) : Space (Fin n) n where
  xs := List.ofFn id
  size := List.length_ofFn
  once := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp only [List.getElem_ofFn, id]
    exact fun eq => (Nat.ne_of_lt lt) (congrArg Fin.val eq)
  all x := List.mem_ofFn.mpr ⟨x,rfl⟩

abbrev Tuple (n b : Nat) := Fin n → Fin b

def tuples (n b : Nat) : Space (Tuple n b) (b^n) := by
  induction n with
  | zero =>
    refine ⟨[fun k => Fin.elim0 k], rfl, by simp, ?_⟩
    intro x
    apply List.mem_singleton.mpr
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    apply relabel (product (digits b) ih)
      (fun p k => Fin.cases p.1 p.2 k) (fun f => (f 0, fun i => f i.succ))
    · intro p; rfl
    · intro f; funext i; cases i using Fin.cases <;> rfl

theorem atMostOne (xs : List X) (once : xs.Nodup) (f : X → Nat)
    (binary : ∀ x, f x ≤ 1)
    (unique : ∀ x y, f x ≠ 0 → f y ≠ 0 → x = y) :
    total xs f ≤ 1 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp once
    rw [total]
    by_cases hx : f x = 0
    · simpa [hx] using ih nd
    have zero : ∀ y ∈ xs, f y = 0 := by
      intro y hy
      apply Classical.byContradiction
      intro h
      exact fresh ((unique x y hx h).symm ▸ hy)
    have z : total xs f = 0 := by
      clear ih nd fresh once
      induction xs with
      | nil => rfl
      | cons y ys ih =>
        rw [total, zero y (by simp), Nat.zero_add]
        exact ih (fun i hi => zero i (List.mem_cons_of_mem _ hi))
    rw [z, Nat.add_zero]
    exact binary x

/-- It suffices to distinguish successful samples by their projected coordinates.
    Collisions between other samples are irrelevant. -/
theorem projection (xs : List X) (once : xs.Nodup) (f : X → Nat)
    (binary : ∀ x, f x ≤ 1) (out : Space Y m) (code : X → Y)
    (unique : ∀ x y, f x ≠ 0 → f y ≠ 0 → code x = code y → x = y) :
    total xs f ≤ m := by
  classical
  let cost := fun x y => if code x = y then f x else 0
  have cover (x : X) : f x ≤ total out.xs (cost x) := by
    simpa only [cost, if_true] using termLe out.xs (cost x) (out.all (code x))
  apply Nat.le_trans (monotone xs cover)
  rw [commute xs out.xs cost]
  have h (j : Y) : total xs (fun x => cost x j) ≤ 1 := by
    apply atMostOne xs once
    · intro x
      unfold cost
      split
      · exact binary x
      · omega
    · intro x y hx hy
      simp only [cost, ne_eq, ite_eq_right_iff, Classical.not_imp] at hx hy
      exact unique x y hx.2 hy.2 (hx.1.trans hy.1.symm)
  simpa only [constant, out.size, Nat.mul_one] using monotone out.xs (g := fun _ => 1) h

end LatticePost.PointMass
