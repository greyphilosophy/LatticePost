import MaskRank

/-!
Concrete matrix separation for LatticePost. Matrix coordinates are the
expanded NTT entries, in row / column / frequency order. Masks and unrounded
outputs are in coefficient order. Only the matrix is indexed in NTT form.
-/
namespace LatticePost.Transform
open LatticePost.PointMass
open scoped Lean.Grind

variable {w : Nat}

def entry (r : Row) (c : Column) (j : Index) : Fin 7680 :=
  ⟨1280*r.val + 256*c.val + j.val, by omega⟩

def output (r : Row) (i : Index) : Fin 1536 :=
  ⟨256*r.val + i.val, by omega⟩

theorem matrixExt {a b : Matrix}
    (h : ∀ r c j, a (entry r c j) = b (entry r c j)) : a = b := by
  funext k
  let r : Row := ⟨k.val/1280,by omega⟩
  let c : Column := ⟨k.val%1280/256,by omega⟩
  let j : Index := ⟨k.val%256,by omega⟩
  have eq : entry r c j = k := by
    apply Fin.ext
    simp only [entry,r,c,j]
    omega
  exact eq ▸ h r c j

private def addTerms (f : Column → F) : List Column → F
  | [] => 0
  | c :: cs => f c + addTerms f cs

private theorem sumSub (f g : Column → F) (cs : List Column) :
    addTerms f cs - addTerms g cs = addTerms (fun c => f c - g c) cs := by
  induction cs with
  | nil => simp only [addTerms]; grind -cutsat
  | cons c cs ih => simp only [addTerms, ← ih]; grind -cutsat

private theorem sumSame (f g : Column → F) (cs : List Column)
    (h : ∀ c ∈ cs, f c = g c) : addTerms f cs = addTerms g cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [addTerms, addTerms, h c (by simp), ih (fun i hi => h i (List.mem_cons_of_mem c hi))]

private theorem oneTerm (f g : Column → F) (cs : List Column) (once : cs.Nodup)
    (p : Column) (hp : p ∈ cs) (rest : ∀ c, c ≠ p → f c = g c)
    (same : addTerms f cs = addTerms g cs) : f p = g p := by
  induction cs with
  | nil => simp at hp
  | cons c cs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp once
    rw [addTerms, addTerms] at same
    by_cases e : c = p
    · subst c
      have eq := sumSame f g cs (fun i hi => rest i (fun he => fresh (he ▸ hi)))
      rw [eq] at same
      grind -cutsat
    · rw [rest c e] at same
      exact ih nd ((List.mem_cons.mp hp).resolve_left (Ne.symm e)) (by grind -cutsat)

/-- A row of five pointwise products, before inverse transformation. -/
def dot (a : Matrix) (r : Row) (x : Mask w) (j : Index) : F :=
  addTerms (fun c => a (entry r c j) * sample x c j) (digits 5).xs

/-- Scaling every input evaluation scales the corresponding row product. -/
theorem dotScale {u : Nat} (a : Matrix) (r : Row) (x : Mask w) (y : Mask u)
    (j : Index) (s : F) (h : ∀ c, sample x c j = s * sample y c j) :
    dot a r x j = s * dot a r y j := by
  suffices go : ∀ cs : List Column,
      addTerms (fun c => a (entry r c j) * sample x c j) cs =
      s * addTerms (fun c => a (entry r c j) * sample y c j) cs from go _
  intro cs
  induction cs with
  | nil => simp only [addTerms]; grind -cutsat
  | cons c cs ih => rw [addTerms,addTerms,h,ih]; grind -cutsat

/-- A linearity step for translating the entire mask box. -/
theorem dotSub {u v : Nat} (a : Matrix) (r : Row)
    (x : Mask w) (y : Mask u) (z : Mask v)
    (h : ∀ c, maskPoly z c = fun i => maskPoly x c i - maskPoly y c i) :
    dot a r z = fun j => dot a r x j - dot a r y j := by
  funext j
  unfold dot
  rw [sumSub]
  apply sumSame
  intro c _
  unfold sample
  rw [h,transformSub]
  grind -cutsat

noncomputable def coeffs (a : Matrix) (r : Row) (x : Mask w) : Poly :=
  inverse (dot a r x)

noncomputable def image (a : Matrix) (x : Mask w) : Image :=
  fun k => (coeffs a ⟨k.val/256,by omega⟩ x ⟨k.val%256,by omega⟩).val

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
  have pivot := oneTerm _ _ _ (digits 5).once c ((digits 5).all c) (by
    intro i hi
    rw [rest i hi]) eq
  apply cancel (a := sample p.1 c j - sample p.2 c j)
  · grind -cutsat
  · grind -cutsat

private noncomputable def retained (p : Mask w × Mask w) (pick : Index → Column)
    (r : Row) : List (Fin 7680) :=
  ((digits 256).xs.flatMap fun j =>
    ((digits 5).xs.erase (pick j)).map fun c => entry r c j) ++
  ((common p).map fun j => entry r (pick j) j)

private theorem retainedSize (p : Mask w × Mask w) (pick : Index → Column)
    (r : Row) : (retained p pick r).length = 1024 + (common p).length := by
  have size := across (digits 256).xs (fun j =>
    ((digits 5).xs.erase (pick j)).map fun c => entry r c j) 4 (by
      intro j
      rw [List.length_map, List.length_erase_of_mem ((digits 5).all _), (digits 5).size])
  rw [(digits 256).size] at size
  unfold retained
  rw [List.length_append, size, List.length_map]

private theorem retainedOther (p : Mask w × Mask w) (pick : Index → Column)
    (r : Row) (j : Index) (c : Column) (h : c ≠ pick j) :
    entry r c j ∈ retained p pick r :=
  List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨j,(digits 256).all j,
    List.mem_map.mpr ⟨c, (List.mem_erase_of_ne h).mpr ((digits 5).all _),rfl⟩⟩))

private theorem retainedZero (p : Mask w × Mask w) (pick : Index → Column)
    (r : Row) (j : Index) (h : j ∈ common p) :
    entry r (pick j) j ∈ retained p pick r :=
  List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j,h,rfl⟩))

set_option exponentiation.threshold 8000 in
noncomputable def box (w : Nat) (hw : 0 < w) : Box Matrix (Mask w) where
  draws := (tuples 1280 w).xs
  positive := by rw [(tuples 1280 w).size]; exact Nat.pow_pos hw
  image := image
  zeros := zeros
  size := zerosSize

/-- There are 6h missing matrix entries. All 6h selected output coordinates
    are genuine polynomial coefficients, as required by the proximity count. -/
theorem matrixRank (hw : 0 < w) : MatrixRank (box w hw) := by
  intro p
  let h := (zeros p).count false
  change ∃ keep : Fin (7680 - 6*h) → Fin 7680, ∃ read : Fin (6*h) → Fin 1536,
      ∀ a b : Matrix, (∀ i, a (keep i) = b (keep i)) →
        (∀ j, center (image a p.1 (read j) - image a p.2 (read j)) =
              center (image b p.1 (read j) - image b p.2 (read j))) → a = b
  obtain ⟨pick, nz⟩ := pivots p
  have dims : (common p).length + h = 256 := complement p
  have keepSize := across (digits 6).xs (retained p pick) _ (retainedSize p pick)
  rw [(digits 6).size, show 6*(1024+(common p).length) = 7680 - 6*h by omega] at keepSize
  obtain ⟨keep,covers⟩ := selector _ keepSize
  have select := upper output (common p).length
  rw [show 256 - (common p).length = h by omega] at select
  obtain ⟨read,high⟩ := select
  refine ⟨keep,read,?_⟩
  intro a b fixed observed
  have kept (r : Row) (e : Fin 7680) (he : e ∈ retained p pick r) : a e = b e := by
    obtain ⟨k,eq⟩ := covers e (List.mem_flatMap.mpr ⟨r,(digits 6).all _,he⟩)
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

theorem matrixRank160 : MatrixRank (box 524483 (by decide)) := matrixRank (by decide)
theorem matrixRank320 : MatrixRank (box 262437 (by decide)) := matrixRank (by decide)
theorem matrixRank413 : MatrixRank (box 175089 (by decide)) := matrixRank (by decide)

set_option exponentiation.threshold 8000 in
private theorem drawsEq (hw : 0 < w) : (box w hw).draws = (tuples 1280 w).xs := rfl

private theorem boxRank (hw : 0 < w) (lt : w ≤ 8380417) :
    MaskRank (box w hw).zeros := maskRank lt

set_option exponentiation.threshold 8000 in
/-- The strict §4 estimate for the three concrete boxes. Uniform expanded NTT
    matrices and uniform independent offsets are enumerated by the theorem.
    Profile choice, translation and target may depend on the entire matrix. -/
theorem expandedPointMass (pick : Matrix → Profile) (shift target : Matrix → Image) :
    total (tuples 7680 8380417).xs
      (chosen (box 524483 (by decide)) (box 262437 (by decide)) (box 175089 (by decide)) pick shift target)
        * 2^2303 < 8380417^7680 * (524483^1280 * (262437^1280 * 175089^1280)) :=
  pointMassFromRanks (box 524483 (by decide)) (box 262437 (by decide)) (box 175089 (by decide))
    (drawsEq _) (drawsEq _) (drawsEq _) (boxRank _ (by decide)) matrixRank160
    (boxRank _ (by decide)) matrixRank320
    (boxRank _ (by decide)) matrixRank413
    pick shift target

#print axioms matrixRank160
#print axioms matrixRank320
#print axioms matrixRank413
#print axioms expandedPointMass

end LatticePost.Transform
