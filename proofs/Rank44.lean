import Counts44

/-! Coordinate separation at all ML-DSA-44 interval widths. Each nonzero
frequency needs one pivot per row. The other three entries are retained. -/

namespace LatticePost.Sign44
open PointMass
open Transform (F Index Poly transform inverse forwardInverse transformSub injective residue)
open Transform (determine selector across upper cancel)
open scoped Lean.Grind
noncomputable section

variable {w : Nat}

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
  have dim : 1024 - 4*z.count true = 4*(256-z.count true) := by omega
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

theorem imageAt (a : Matrix) (x : Mask w) (r : Row) (i : Index) :
    image a x (output r i) = ((coeffs a r x i).val : Int) := by
  have er : (⟨(output r i).val/256,by omega⟩ : Row) = r := by
    apply Fin.ext; simp only [output]; omega
  have ei : (⟨(output r i).val%256,by omega⟩ : Index) = i := by
    apply Fin.ext; simp only [output]; omega
  unfold image
  rw [er,ei]

noncomputable def difference (a : Matrix) (r : Row) (p : Mask w × Mask w) : Poly :=
  fun i => coeffs a r p.1 i - coeffs a r p.2 i

theorem atFrequency (a : Matrix) (r : Row) (p : Mask w × Mask w) (j : Index) :
    transform (difference a r p) j = dot a r p.1 j - dot a r p.2 j := by
  unfold difference coeffs
  rw [transformSub, forwardInverse, forwardInverse]

theorem commonZero (a : Matrix) (r : Row) (p : Mask w × Mask w) (j : Index)
    (hj : j ∈ common p) : transform (difference a r p) j = 0 := by
  have h := (inCommon p j).mp hj
  rw [atFrequency]
  have eq : dot a r p.1 j = dot a r p.2 j := by
    apply sumSame
    intro c _
    rw [h c]
  rw [eq]
  grind -cutsat

private theorem centerSub {x y z t : F}
    (h : center ((x.val : Int)-y.val) = center ((z.val : Int)-t.val)) :
    x-y = z-t := by
  apply Fin.ext
  simp only [Fin.sub_def]
  unfold center at h
  omega

/-- Only the highest h coefficients of each difference polynomial have to
    be read. The d common zeros provide its other 256-h constraints. -/
theorem outputAgreement (a b : Matrix) (p : Mask w × Mask w) (r : Row)
    (read : ∀ i : Index, (common p).length ≤ i.val →
      center (image a p.1 (output r i) - image a p.2 (output r i)) =
      center (image b p.1 (output r i) - image b p.2 (output r i))) :
    difference a r p = difference b r p := by
  apply determine _ _ (common p) (commonOnce _) (commonLe _)
  · intro j hj
    rw [commonZero a r p j hj, commonZero b r p j hj]
  · intro i hi
    have e := read i hi
    rw [imageAt,imageAt,imageAt,imageAt] at e
    exact centerSub e

/-- At every active frequency select a column with a nonzero difference.
    At the common zeros all entries will be retained, so any column works. -/
private theorem pivots (p : Mask w × Mask w) :
    ∃ pick : Index → Column, ∀ j, j ∉ common p →
      sample p.1 (pick j) j ≠ sample p.2 (pick j) j := by
  have find (j : Index) : ∃ c, j ∉ common p → sample p.1 c j ≠ sample p.2 c j := by
    by_cases hj : j ∈ common p
    · exact ⟨0, fun h => False.elim (h hj)⟩
    rw [inCommon] at hj
    obtain ⟨c,hc⟩ := Classical.not_forall.mp hj
    exact ⟨c, fun _ => hc⟩
  exact ⟨fun j => Classical.choose (find j), fun j => Classical.choose_spec (find j)⟩

/-- Equal output differences and equal nonpivot entries force the pivot
    entry to agree, by cancellation in the field. -/
private theorem recoverPivot (p : Mask w × Mask w) (a b : Matrix) (r : Row) (j : Index)
    (c : Column) (nz : sample p.1 c j ≠ sample p.2 c j)
    (rest : ∀ i, i ≠ c → a (entry r i j) = b (entry r i j))
    (same : difference a r p = difference b r p) :
    a (entry r c j) = b (entry r c j) := by
  have eq := congrArg (fun f => transform f j) same
  change transform (difference a r p) j = transform (difference b r p) j at eq
  rw [atFrequency, atFrequency] at eq
  unfold dot at eq
  rw [sumSub, sumSub] at eq
  have pivot := oneTerm _ _ _ (digits 4).once c ((digits 4).all c) (by
    intro i hi
    rw [rest i hi]) eq
  apply cancel (a := sample p.1 c j - sample p.2 c j)
  · grind -cutsat
  · grind -cutsat

private noncomputable def retained (p : Mask w × Mask w) (pick : Index → Column)
    (r : Row) : List (Fin 4096) :=
  ((digits 256).xs.flatMap fun j =>
    ((digits 4).xs.erase (pick j)).map fun c => entry r c j) ++
  ((common p).map fun j => entry r (pick j) j)

private theorem retainedSize (p : Mask w × Mask w) (pick : Index → Column)
    (r : Row) : (retained p pick r).length = 768 + (common p).length := by
  have size := across (digits 256).xs (fun j =>
    ((digits 4).xs.erase (pick j)).map fun c => entry r c j) 3 (by
      intro j
      rw [List.length_map, List.length_erase_of_mem ((digits 4).all _), (digits 4).size])
  rw [(digits 256).size] at size
  unfold retained
  rw [List.length_append, size, List.length_map]

private theorem retainedOther (p : Mask w × Mask w) (pick : Index → Column)
    (r : Row) (j : Index) (c : Column) (h : c ≠ pick j) :
    entry r c j ∈ retained p pick r :=
  List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨j,(digits 256).all j,
    List.mem_map.mpr ⟨c, (List.mem_erase_of_ne h).mpr ((digits 4).all _),rfl⟩⟩))

private theorem retainedZero (p : Mask w × Mask w) (pick : Index → Column)
    (r : Row) (j : Index) (h : j ∈ common p) :
    entry r (pick j) j ∈ retained p pick r :=
  List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j,h,rfl⟩))

set_option exponentiation.threshold 8000 in
noncomputable def box (w : Nat) (hw : 0 < w) : Box Matrix (Mask w) where
  draws := (tuples 1024 w).xs
  positive := by rw [(tuples 1024 w).size]; exact Nat.pow_pos hw
  image := image
  zeros := zeros
  size := zerosSize

/-- There are 4h missing matrix entries. All 4h selected output coordinates
    are genuine polynomial coefficients, as required by the proximity count. -/
theorem matrixRank (hw : 0 < w) : MatrixRank (box w hw) := by
  intro p
  let h := (zeros p).count false
  change ∃ keep : Fin (4096 - 4*h) → Fin 4096, ∃ read : Fin (4*h) → Fin 1024,
      ∀ a b : Matrix, (∀ i, a (keep i) = b (keep i)) →
        (∀ j, center (image a p.1 (read j) - image a p.2 (read j)) =
              center (image b p.1 (read j) - image b p.2 (read j))) → a = b
  obtain ⟨pick, nz⟩ := pivots p
  have dims : (common p).length + h = 256 := complement p
  have keepSize := across (digits 4).xs (retained p pick) _ (retainedSize p pick)
  rw [(digits 4).size, show 4*(768+(common p).length) = 4096 - 4*h by omega] at keepSize
  obtain ⟨keep,covers⟩ := selector _ keepSize
  have select := upper output (common p).length
  rw [show 256 - (common p).length = h by omega] at select
  obtain ⟨read,high⟩ := select
  refine ⟨keep,read,?_⟩
  intro a b fixed observed
  have kept (r : Row) (e : Fin 4096) (he : e ∈ retained p pick r) : a e = b e := by
    obtain ⟨k,eq⟩ := covers e (List.mem_flatMap.mpr ⟨r,(digits 4).all _,he⟩)
    exact eq ▸ fixed k
  have same (r : Row) : difference a r p = difference b r p := by
    apply outputAgreement
    intro i hi
    obtain ⟨k,eq⟩ := high r i hi
    rw [← eq]
    exact observed k
  apply matrixExt
  intro r c j
  have rest (i : Column) (ne : i ≠ pick j) := kept r _ (retainedOther p pick r j i ne)
  by_cases e : c = pick j
  · subst c
    by_cases hj : j ∈ common p
    · exact kept r _ (retainedZero p pick r j hj)
    · exact recoverPivot p a b r j (pick j) (nz j hj) rest (same r)
  · exact rest c e

#print axioms maskRank
#print axioms matrixRank

end
end LatticePost.Sign44
