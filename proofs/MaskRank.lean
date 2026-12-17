import Ranks
import Interpolation

/-!
The five input polynomials are in coefficient order. At a common zero, their
evaluations are equal for the two masks. Keeping the top coefficients of
each polynomial is enough, uniformly for all pairs with this zero pattern.
-/
namespace LatticePost.Transform
open LatticePost.PointMass

abbrev Column := Fin 5
abbrev Row := Fin 6
variable {w : Nat}

def maskIndex (c : Column) (i : Index) : Fin 1280 :=
  ⟨256*c.val + i.val, by omega⟩

def maskPoly (x : Mask w) (c : Column) : Poly :=
  fun i => ⟨(x (maskIndex c i)).val % 8380417, Nat.mod_lt _ (by decide)⟩

def sample (x : Mask w) (c : Column) (j : Index) : F := transform (maskPoly x c) j

noncomputable def quiet (p : Mask w × Mask w) (j : Index) : Bool := by
  classical
  exact decide (∀ c, sample p.1 c j = sample p.2 c j)

theorem quiet_iff (p : Mask w × Mask w) (j : Index) :
    quiet p j = true ↔ ∀ c, sample p.1 c j = sample p.2 c j := by
  classical
  simp only [quiet, decide_eq_true_eq]

noncomputable def zeros (p : Mask w × Mask w) : List Bool :=
  (digits 256).xs.map (quiet p)

noncomputable def common (p : Mask w × Mask w) : List Index :=
  (digits 256).xs.filter (quiet p)

theorem zerosSize (p : Mask w × Mask w) : (zeros p).length = 256 :=
  (List.length_map _).trans (digits 256).size

theorem commonSize (p : Mask w × Mask w) :
    (common p).length = (zeros p).count true := by
  unfold common zeros
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  have eq (b : Bool) : (b == true) = b := by cases b <;> rfl
  simp only [Function.comp_def, eq]

theorem commonOnce (p : Mask w × Mask w) : (common p).Nodup :=
  List.Pairwise.filter _ (digits 256).once

theorem commonLe (p : Mask w × Mask w) : (common p).length ≤ 256 :=
  Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (digits 256).size)

theorem inCommon (p : Mask w × Mask w) (j : Index) :
    j ∈ common p ↔ ∀ c, sample p.1 c j = sample p.2 c j := by
  rw [← quiet_iff, common, List.mem_filter, and_iff_right ((digits 256).all _)]

theorem complement (p : Mask w × Mask w) :
    (common p).length + (zeros p).count false = 256 := by
  have splitCount (z : List Bool) : z.count true + z.count false = z.length := by
    induction z with
    | nil => rfl
    | cons t rest ih => cases t <;> simp only [List.count_cons, List.length_cons] <;>
        simp <;> omega
  rw [commonSize, splitCount, zerosSize]

private theorem filterCongr {A : Type} (f g : A → Bool) (xs : List A)
    (h : xs.map f = xs.map g) : xs.filter f = xs.filter g := by
  induction xs with
  | nil => simp only [List.filter_nil]
  | cons i xs ih =>
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.filter_cons, List.filter_cons, h.1, ih h.2]

private theorem sameCommon {p t : Mask w × Mask w} (h : zeros p = zeros t) :
    common p = common t := filterCongr (quiet p) (quiet t) (digits 256).xs h

/-- Enumerate the retained coordinates with exactly the type the counting
    theorem requires. The proof uses coverage, never an assumed rank. -/
theorem selector {A : Type} {n : Nat} (xs : List A) (size : xs.length = n) :
    ∃ f : Fin n → A, ∀ x ∈ xs, ∃ i, f i = x := by
  subst n
  exact ⟨xs.get, fun _ hx => List.get_of_mem hx⟩

theorem across {A B : Type} (xs : List A) (f : A → List B)
    (m : Nat) (size : ∀ x, (f x).length = m) :
    (xs.flatMap f).length = xs.length * m := by
  simp only [List.length_flatMap, size, List.map_const', List.sum_replicate_nat]

/-- The final coefficients of each block, for any number of polynomials. -/
theorem upper {n : Nat} {Y : Type} (index : Fin n → Index → Y) (d : Nat) :
    ∃ f : Fin (n*(256-d)) → Y, ∀ r i, d ≤ i.val → ∃ k, f k = index r i := by
  let add : Fin (256-d) → Index := fun k => ⟨d+k.val,by omega⟩
  let xs := (digits (256-d)).xs.map add
  have len : xs.length = 256-d := (List.length_map _).trans (digits _).size
  have member (i : Index) (hi : d ≤ i.val) : i ∈ xs := by
    refine List.mem_map.mpr ⟨⟨i.val-d,by omega⟩, (digits _).all _, ?_⟩
    exact Fin.ext (Nat.add_sub_of_le hi)
  let block := fun r => xs.map (index r)
  have size := across (digits n).xs block (256-d)
    (fun _ => (List.length_map _).trans len)
  rw [(digits n).size] at size
  obtain ⟨f,hf⟩ := selector _ size
  exact ⟨f, fun r i hi => hf _ (List.mem_flatMap.mpr
    ⟨r, (digits n).all r, List.mem_map.mpr ⟨i,member i hi,rfl⟩⟩)⟩

theorem maskExt (hw : w ≤ 8380417) {x y : Mask w}
    (h : ∀ c, maskPoly x c = maskPoly y c) : x = y := by
  funext k
  let c : Column := ⟨k.val / 256, by omega⟩
  let i : Index := ⟨k.val % 256, by omega⟩
  have equal := congrArg Fin.val (congrFun (h c) i)
  have e : maskIndex c i = k := Fin.ext (Nat.div_add_mod _ _)
  simp only [maskPoly, e] at equal
  apply Fin.ext
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (x k).isLt hw),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (y k).isLt hw)] at equal
  exact equal

theorem maskRank (hw : w ≤ 8380417) : MaskRank (zeros (w := w)) := by
  intro z hz
  have le := List.count_le_length (a := true) (l := z)
  have dim : 1280 - 5*z.count true = 5*(256-z.count true) := by omega
  rw [dim]
  obtain ⟨keep, cover⟩ := upper maskIndex (z.count true)
  refine ⟨keep, ?_⟩
  intro x y u hx hy kept
  apply maskExt hw
  intro c
  apply determine _ _ (common (x,u)) (commonOnce _) (commonLe _)
  · intro j hj
    have hj' : j ∈ common (y,u) := sameCommon (hx.trans hy.symm) ▸ hj
    exact ((inCommon _ j).mp hj c).trans (((inCommon _ j).mp hj' c).symm)
  · intro i hi
    rw [commonSize, hx] at hi
    obtain ⟨k,e⟩ := cover c i hi
    have eq := kept k
    rw [e] at eq
    simp only [maskPoly, eq]

theorem maskRank160 : MaskRank (zeros (w := 524483)) := maskRank (by decide)
theorem maskRank320 : MaskRank (zeros (w := 262437)) := maskRank (by decide)
theorem maskRank413 : MaskRank (zeros (w := 175089)) := maskRank (by decide)

#print axioms maskRank160
#print axioms maskRank320
#print axioms maskRank413
end LatticePost.Transform
