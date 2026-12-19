import IdealExpansion

/-! Count the distinct signed supports needed for an honest response.
    The order in which the challenge sampler filled them does not
    affect the response shift. -/
namespace LatticePost.Reference.Support
open ClassicalGame Transform
open PointMass (digits)
open Fork.Ideal (Word words weight)

def atIndex : List Term → Index → Option Bool
  | [],_ => none
  | t::ts,j => if t.1 = j then some t.2 else atIndex ts j

theorem found (ts : List Term) (j : Index) :
    (atIndex ts j).isSome = true ↔ j ∈ ts.map Prod.fst := by
  induction ts with
  | nil => simp [atIndex]
  | cons t ts ih =>
    by_cases eq : t.1 = j
    · simp [atIndex,eq]
    · simp [atIndex,eq,ih,Ne.symm eq]

theorem exactSign (ts : List Term) (nd : (ts.map Prod.fst).Nodup) (t : Term) :
    atIndex ts t.1 = some t.2 ↔ t ∈ ts := by
  induction ts with
  | nil => simp [atIndex]
  | cons a ts ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    by_cases h : a.1 = t.1
    · have no : t ∉ ts := by
        intro yes
        exact nd.1 (List.mem_map.mpr ⟨t,yes,h.symm⟩)
      simp [atIndex,h,no,Prod.ext_iff,eq_comm]
    · have ne : t ≠ a := fun e => h (congrArg Prod.fst e.symm)
      simp [atIndex,h,ne,ih nd.2]

def encode (ts : List Term) := (digits 256).xs.map (atIndex ts)

theorem filtered (ts : List Term) (xs : List Index) :
    weight (xs.map (atIndex ts)) =
      (xs.filter (fun i => decide (i ∈ ts.map Prod.fst))).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h := found ts a
    simp only [List.filter_cons,decide_eq_true_eq,← h]
    cases e : atIndex ts a <;> simp [weight,e,ih]

theorem weightEq (ts : List Term) (nd : (ts.map Prod.fst).Nodup) :
    weight (encode ts) = ts.length := by
  rw [encode,filtered]
  have perm : ((digits 256).xs.filter fun i => decide (i ∈ ts.map Prod.fst)).Perm
      (ts.map Prod.fst) := by
    apply List.perm_iff_count.mpr
    intro i
    rw [List.Nodup.count ((digits 256).once.filter _),nd.count]
    simp [(digits 256).all]
  exact perm.length_eq.trans (List.length_map _)

theorem distinct (ts : List Term) (nd : (ts.map Prod.fst).Nodup) : ts.Nodup := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    exact List.nodup_cons.mpr ⟨fun h => nd.1 (List.mem_map.mpr ⟨_,h,rfl⟩),ih nd.2⟩

theorem sameSupport (xs ys : List Term) (hx : (xs.map Prod.fst).Nodup)
    (hy : (ys.map Prod.fst).Nodup) (eq : encode xs = encode ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro t
  have e := List.map_inj_left.mp eq t.1 ((digits 256).all t.1)
  rw [(distinct xs hx).count,(distinct ys hy).count]
  simp only [← exactSign xs hx,← exactSign ys hy,e]

theorem sameAction (x : Signed) (xs ys : List Term) (h : xs.Perm ys) :
    action x xs = action x ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [action,ih]
  | swap a b xs =>
    funext j
    simp only [action]
    split <;> split <;> omega
  | trans _ _ ab bc => exact ab.trans bc

#print axioms weightEq
#print axioms sameSupport
#print axioms sameAction
end LatticePost.Reference.Support
