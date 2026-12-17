import Std

/-!
A decision bound for a change at a uniformly hidden query prefix.
We use the real part of an inner product, squared lengths, and the local
properties of one query. No oracle table or state vector is enumerated.
The interpretation of a circuit as these interfaces is a paper argument.
-/
namespace LatticePost.Hidden
open Lean.Grind
attribute [local instance] Semiring.natCast
variable {R V X : Type} [CommRing R] [LinearOrder R] [OrderedRing R]

/-- Real part of the inner product. The inequality is squared distance
    nonnegativity. No completeness or dimension assumption is needed. -/
structure Geometry (R V : Type) [CommRing R] [LinearOrder R] [OrderedRing R] where
  ip : V → V → R
  opposite : V → V
  flip : ∀ v w, ip (opposite v) w = -ip v w
  same : ∀ v, ip (opposite v) (opposite v) = ip v v
  dist : ∀ v w, 2 * ip v w ≤ ip v v + ip w w

variable (g : Geometry R V)
def energy (v : V) := g.ip v v
def sum (xs : List X) (f : X → R) := (xs.map f).foldr (· + ·) 0

omit [LinearOrder R] [OrderedRing R] in
private theorem sumAdd (xs : List X) (a b : X → R) :
    sum xs (fun x => a x + b x) = sum xs a + sum xs b := by
  unfold sum
  induction xs with
  | nil => simp only [List.map_nil,List.foldr_nil]; grind
  | cons x xs ih => simp only [List.map_cons,List.foldr_cons,ih]; grind

private theorem sumLe (xs : List X) {a b : X → R} (h : ∀ x, a x ≤ b x) :
    sum xs a ≤ sum xs b := by
  unfold sum
  induction xs with
  | nil => exact Preorder.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons,List.foldr_cons]
    have := h x
    grind

omit [LinearOrder R] [OrderedRing R] in
private theorem sumZero (xs : List X) : sum xs (fun _ => (0 : R)) = 0 := by
  unfold sum
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.foldr_cons,ih]; grind

/-- A contraction with a specified adjoint. -/
structure Op where
  act : V → V
  back : V → V
  adj : ∀ v w, g.ip v (act w) = g.ip (back v) w
  forward : ∀ v, energy g (act v) ≤ energy g v
  reverse : ∀ v, energy g (back v) ≤ energy g v

/-- The query address is preserved by both oracle calls. Common gates
    around the calls can be absorbed into the two systems of projections.
    The sum bounds express disjointness of the possible hidden blocks. -/
structure Slot (xs : List X) where
  base : Op g
  change : X → Op g
  src : X → V → V
  dst : X → V → V
  srcSum : ∀ v, sum xs (fun x => energy g (src x v)) ≤ energy g v
  dstSum : ∀ v, sum xs (fun x => energy g (dst x v)) ≤ energy g v
  shrink : ∀ x v, energy g (dst x v) ≤ energy g v
  idem : ∀ x v, dst x (dst x v) = dst x v
  support : ∀ x v w, g.ip v (base.act w) - g.ip v ((change x).act w) =
    g.ip (dst x v) (base.act (src x w)) - g.ip (dst x v) ((change x).act (src x w))

variable {g} {xs : List X}

def delta (s : Slot g xs) (x : X) (v u : V) :=
  g.ip v (s.base.act u) - g.ip v ((s.change x).act u)

theorem localCost (s : Slot g xs) (x : X) (v u : V) :
    delta s x v u ≤ energy g (s.dst x v) + energy g (s.src x u) := by
  let a := s.dst x v
  let w := s.src x u
  have first := g.dist a (s.base.act w)
  have second := g.dist (g.opposite a) ((s.change x).act w)
  rw [g.flip, g.same] at second
  have p := s.base.forward w
  have q := (s.change x).forward w
  unfold delta
  rw [s.support]
  unfold energy at *
  grind

theorem localSum (s : Slot g xs) (u : V) (ok : energy g u ≤ 1)
    (v : X → V) (small : sum xs (fun x => energy g (s.dst x (v x))) ≤ 1) :
    sum xs (fun x => delta s x (v x) u) ≤ 2 := by
  have h := sumLe xs (fun x => localCost s x (v x) u)
  rw [sumAdd] at h
  have := s.srcSum u
  grind

/-- Stages are stored last first. Both computations start from the same u.
    The changed computation uses the same hidden x at every stage. -/
def refRun (u : V) : List (Slot g xs) → V
  | [] => u
  | s :: ss => s.base.act (refRun u ss)

def altRun (u : V) (x : X) : List (Slot g xs) → V
  | [] => u
  | s :: ss => (s.change x).act (altRun u x ss)

def difference (u : V) (ss : List (Slot g xs)) (v : X → V) :=
  sum xs fun x => g.ip (v x) (refRun u ss) - g.ip (v x) (altRun u x ss)

private theorem smallRef (u : V) (ok : energy g u ≤ 1) (ss : List (Slot g xs)) :
    energy g (refRun u ss) ≤ 1 := by
  induction ss with
  | nil => exact ok
  | cons s ss ih => exact Preorder.le_trans (s.base.forward _) ih

private theorem start (u : V) (v : X → V) :
    difference (g := g) (xs := xs) u [] v = 0 := by
  unfold difference
  simp only [refRun,altRun,AddCommGroup.sub_self,sumZero]

private theorem advance (u : V) (s : Slot g xs) (ss : List (Slot g xs)) (v : X → V) :
    difference u (s::ss) v =
    difference u ss (fun x => (s.change x).back (v x)) +
    sum xs (fun x => delta s x (v x) (refRun u ss)) := by
  unfold difference
  rw [← sumAdd]
  apply congrArg (sum xs)
  funext x
  rw [refRun,altRun,delta,← (s.change x).adj,← (s.change x).adj]
  grind

/-- A different test vector may be used for each hidden address provided
    that their squared lengths sum to at most one. -/
theorem family (u : V) (ok : energy g u ≤ 1) (ss : List (Slot g xs))
    (v : X → V) (small : sum xs (fun x => energy g (v x)) ≤ 1) :
    difference u ss v ≤ 2 * (Nat.cast ss.length : R) := by
  induction ss generalizing v with
  | nil => rw [start,List.length_nil,Semiring.natCast_zero]; grind
  | cons s ss ih =>
    have a := ih (fun x => (s.change x).back (v x))
      (Preorder.le_trans (sumLe xs (fun x => (s.change x).reverse (v x))) small)
    have b := localSum s _ (smallRef u ok ss) v
      (Preorder.le_trans (sumLe xs (fun x => s.shrink x (v x))) small)
    rw [advance,List.length_cons,Semiring.natCast_add,Semiring.natCast_one]
    grind

/-- Pull a common vector back through the ordinary gate. Its correction
    for the changed gate is supported on the hidden address only. -/
private theorem pull (s : Slot g xs) (x : X) (v w : V) :
    g.ip ((s.change x).back v) w =
      g.ip (s.base.back v) w + g.ip ((s.change x).back (s.dst x v)) w +
      g.ip (g.opposite (s.base.back (s.dst x v))) w := by
  have a := s.support x v w
  have b := s.support x (s.dst x v) w
  rw [s.idem] at b
  rw [g.flip, ← s.base.adj, ← s.base.adj, ← (s.change x).adj, ← (s.change x).adj]
  grind

private theorem branches (u : V) (s : Slot g xs) (ss : List (Slot g xs)) (v : V) :
    difference u ss (fun x => (s.change x).back v) =
      difference u ss (fun _ => s.base.back v) +
      difference u ss (fun x => (s.change x).back (s.dst x v)) +
      difference u ss (fun x => g.opposite (s.base.back (s.dst x v))) := by
  unfold difference
  rw [← sumAdd, ← sumAdd]
  apply congrArg (sum xs)
  funext x
  rw [pull s x v (refRun u ss),pull s x v (altRun u x ss)]
  grind

/-- For a single test independent of x there is no factor growing
    with the number of possible hidden addresses. -/
theorem common (u : V) (ok : energy g u ≤ 1) (ss : List (Slot g xs))
    (v : V) (small : energy g v ≤ 1) :
    difference u ss (fun _ => v) ≤ 2 * (Nat.cast ss.length : R)^2 := by
  induction ss generalizing v with
  | nil => rw [start,List.length_nil,Semiring.natCast_zero]; grind
  | cons s ss ih =>
    have h := Preorder.le_trans (s.dstSum v) small
    have a := ih _ (Preorder.le_trans (s.base.reverse v) small)
    have b := family u ok ss (fun x => (s.change x).back (s.dst x v))
      (Preorder.le_trans (sumLe xs (fun x => (s.change x).reverse (s.dst x v))) h)
    have c := family u ok ss (fun x => g.opposite (s.base.back (s.dst x v))) (by
      simp only [energy,g.same]
      exact Preorder.le_trans (sumLe xs (fun x => s.base.reverse (s.dst x v))) h)
    have d := localSum s _ (smallRef u ok ss) (fun _ => v) h
    rw [advance,branches,List.length_cons,Semiring.natCast_add,Semiring.natCast_one]
    have step (n : R) : 2*(n+1)^2 = 2*n^2 + 2*n + 2*n + 2 := by grind
    rw [step]
    grind

def probability (event : Op g) (u : V) := energy g (event.act u)

/-- Multiply through by the population size. For a uniform address the
    reference success probability exceeds the changed one by at most
    4 q² / N. Applying this to the complementary outcome gives the other
    direction for normalized computations. -/
theorem hiddenPrefix (u : V) (ok : energy g u ≤ 1) (ss : List (Slot g xs)) (event : Op g) :
    sum xs (fun x => probability event (refRun u ss) - probability event (altRun u x ss)) ≤
      4 * (Nat.cast ss.length : R)^2 := by
  let a := refRun u ss
  let v := event.back (event.act a)
  have hv : energy g v ≤ 1 := Preorder.le_trans (event.reverse _)
    (Preorder.le_trans (event.forward _) (smallRef u ok ss))
  let f := fun x => g.ip v a - g.ip v (altRun u x ss)
  have per (x : X) : probability event a - probability event (altRun u x ss) ≤ f x + f x := by
    have h := g.dist (event.act a) (event.act (altRun u x ss))
    unfold probability energy f v
    rw [← event.adj, ← event.adj]
    grind
  refine Preorder.le_trans (sumLe xs per) ?_
  rw [sumAdd]
  have h : sum xs f ≤ 2 * (Nat.cast ss.length : R)^2 := common u ok ss v hv
  grind

#print axioms family
#print axioms common
#print axioms hiddenPrefix

end LatticePost.Hidden
