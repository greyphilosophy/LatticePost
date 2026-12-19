import Modulus
import Space

/-!
Interpolation by root counting. If the highest 256-d coefficients are known,
values at any d distinct roots determine the remaining d coefficients.
-/
namespace LatticePost.Transform
open scoped Lean.Grind
open LatticePost.PointMass

def eval : List F → F → F
  | [], _ => 0
  | x :: xs, t => x + t * eval xs t

/-- Synthetic division. The head of this list is the value at a, and the
    remaining entries are coefficients of the quotient by X - a. -/
private def slopes (a : F) : List F → List F
  | [] => []
  | x :: xs => eval (x::xs) a :: slopes a xs

private theorem slopeSize (a : F) (xs : List F) : (slopes a xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x _ ih => simp [slopes, ih]

private theorem slopeInj (a : F) (xs ys : List F)
    (he : slopes a xs = slopes a ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [slopes]
  | cons x xs ih =>
    cases ys with
    | nil => simp [slopes] at he
    | cons y ys =>
      simp only [slopes, List.cons.injEq] at he
      have rest := ih _ he.2
      subst ys
      have eq := he.1
      simp only [eval] at eq
      have xy : x = y := by grind -cutsat
      rw [xy]

private theorem divided (a t : F) (xs : List F) :
    t * eval xs t - a * eval xs a = (t - a) * eval (slopes a xs) t := by
  induction xs with
  | nil => simp only [eval, slopes]; grind -cutsat
  | cons x xs ih =>
    simp only [eval, slopes]
    grind -cutsat

private theorem uniqueEval (ts : List F) (nd : ts.Nodup) (xs ys : List F)
    (hx : xs.length = ts.length) (hy : ys.length = ts.length)
    (h : ∀ t ∈ ts, eval xs t = eval ys t) : xs = ys := by
  induction ts generalizing xs ys with
  | nil => simp at hx hy; rw [hx,hy]
  | cons a ts ih =>
    obtain ⟨fresh, uniq⟩ := List.nodup_cons.mp nd
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        simp only [List.length_cons,Nat.succ.injEq] at hx hy
        have ha := h a (by simp)
        simp only [eval] at ha
        have same : slopes a xs = slopes a ys := by
          apply ih uniq _ _ ((slopeSize _ _).trans hx) ((slopeSize _ _).trans hy)
          intro t ht
          have ne : t ≠ a := fun e => fresh (e ▸ ht)
          have nz : t-a ≠ 0 := by grind -cutsat
          apply cancel nz
          rw [← divided, ← divided]
          have he := h t (List.mem_cons_of_mem a ht)
          simp only [eval] at he
          grind -cutsat
        have rest := slopeInj a xs ys same
        subst ys
        have xy : x = y := by grind -cutsat
        rw [xy]

private theorem cut (d : Nat) (xs ys : List F) (t : F) (len : xs.length = ys.length)
    (tail : xs.drop d = ys.drop d) (eq : eval xs t = eval ys t) :
    eval (xs.take d) t = eval (ys.take d) t := by
  suffices h : eval xs t - eval ys t = eval (xs.take d) t - eval (ys.take d) t by grind -cutsat
  clear eq
  induction d generalizing xs ys with
  | zero => simp at tail; simp only [List.take_zero, tail]; grind -cutsat
  | succ d ih =>
    cases xs <;> cases ys
    · rfl
    · simp at len
    · simp at len
    · rename_i x xs y ys
      simp only [List.length_cons, Nat.succ.injEq, List.drop_succ_cons] at tail len
      have ht := ih xs ys len tail
      simp only [List.take_succ_cons, eval]
      grind -cutsat

abbrev Poly := Index → F
def transform (x : Poly) (j : Index) : F := eval (List.ofFn x) (root j)

theorem determine (x y : Poly) (ts : List Index) (nd : ts.Nodup)
    (le : ts.length ≤ 256) (same : ∀ j ∈ ts, transform x j = transform y j)
    (tail : ∀ i : Index, ts.length ≤ i.val → x i = y i) : x = y := by
  have dropped : (List.ofFn x).drop ts.length = (List.ofFn y).drop ts.length := by
    apply List.ext_getElem (by simp only [List.length_drop, List.length_ofFn])
    intro j h g
    simp only [List.getElem_drop, List.getElem_ofFn]
    exact tail _ (Nat.le_add_right _ _)
  have nd' : (ts.map root).Nodup := by
    apply List.pairwise_map.mpr
    exact nd.imp (fun h eq => h (distinct eq))
  have top := uniqueEval _ nd' ((List.ofFn x).take ts.length) ((List.ofFn y).take ts.length)
    (by simp only [List.length_take, List.length_ofFn, Nat.min_eq_left le, List.length_map]) (by simp only [List.length_take, List.length_ofFn, Nat.min_eq_left le, List.length_map]) (by
      intro t ht
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
      exact cut _ _ _ _ (by simp only [List.length_ofFn]) dropped (same _ hj))
  have eq : List.ofFn x = List.ofFn y := by
    calc
      _ = _ := (List.take_append_drop ts.length (List.ofFn x)).symm
      _ = (List.ofFn y).take ts.length ++ (List.ofFn y).drop ts.length := by rw [top,dropped]
      _ = _ := List.take_append_drop _ _
  funext j
  have extract {n : Nat} (f g : Fin n → F) (e : List.ofFn f = List.ofFn g) (i : Fin n) :
      f i = g i := by
    have ht := congrArg (fun xs => xs[i.val]?) e
    simpa [List.getElem?_ofFn, i.isLt] using ht
  exact extract x y eq j

theorem injective {x y : Poly} (h : transform x = transform y) : x = y := by
  let indices := digits 256
  apply determine x y indices.xs indices.once (Nat.le_of_eq indices.size)
  · exact fun i _ => congrFun h i
  · intro i hi
    rw [indices.size] at hi
    exact False.elim (Nat.not_le_of_gt i.isLt hi)

/-- An injection of a finite space into itself is onto. Otherwise the missing
    element could be added to the image without introducing duplicates. -/
theorem finiteOnto {X : Type} {n : Nat} (a : Space X n) (f : X → X)
    (hinj : ∀ x y, f x = f y → x = y) (y : X) : ∃ x, f x = y := by
  by_cases present : y ∈ a.xs.map f
  · obtain ⟨x,_,eq⟩ := List.mem_map.mp present
    exact ⟨x,eq⟩
  have once : (a.xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact a.once.imp (fun h eq => h (hinj _ _ eq))
  have bound := projection (y :: a.xs.map f) (List.nodup_cons.mpr ⟨present,once⟩)
    (fun _ => 1) (fun _ => Nat.le_refl _) a id (fun _ _ _ _ h => h)
  rw [constant,List.length_cons,List.length_map,a.size,Nat.mul_one] at bound
  omega

theorem surjective (y : Poly) : ∃ x, transform x = y :=
  finiteOnto (tuples 256 8380417) transform (fun _ _ => injective) y

noncomputable def inverse (y : Poly) : Poly := Classical.choose (surjective y)

theorem forwardInverse (y : Poly) : transform (inverse y) = y :=
  Classical.choose_spec (surjective y)

theorem inverseForward (x : Poly) : inverse (transform x) = x :=
  injective (forwardInverse _)

private theorem evalSub {n : Nat} (x y : Fin n → F) (t : F) :
    eval (List.ofFn (fun i => x i - y i)) t =
    eval (List.ofFn x) t - eval (List.ofFn y) t := by
  induction n with
  | zero => simp only [List.ofFn_zero,eval]; grind -cutsat
  | succ n ih =>
    simp only [List.ofFn_succ,eval]
    rw [ih (fun i => x i.succ) (fun i => y i.succ)]
    grind -cutsat

theorem transformSub (x y : Poly) (j : Index) :
    transform (fun i => x i - y i) j = transform x j - transform y j :=
  evalSub _ _ _

#print axioms determine
#print axioms forwardInverse
#print axioms inverseForward
#print axioms transformSub
end LatticePost.Transform
