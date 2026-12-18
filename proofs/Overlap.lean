import ReadVariance
import AbsoluteVariance

/-! A fixed signed shift uses each low digit in at most one output
    coordinate. Summing over the support bounds the actual overlap. -/
namespace LatticePost.Completion.Variance
open PointMass
open Transform (Index)
open ClassicalGame (Term action)
variable {I : Type} {N : Nat}
set_option maxHeartbeats 1100000

theorem once (is : List I) (p : I → Bool) (nd : is.Nodup)
    (inj : ∀ i k, p i = true → p k = true → i = k) : is.countP p ≤ 1 := by
  induction is with
  | nil => simp
  | cons i is ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    rw [List.countP_cons]
    split
    · rename_i h
      have zero : is.countP p = 0 := List.countP_eq_zero.mpr (by
        intro j mem e
        exact out ((inj j i e h) ▸ mem))
      rw [zero]; decide
    · exact ih tail

theorem unionCount (is : List I) (p q : I → Bool) :
    is.countP (fun i => p i || q i) ≤ is.countP p + is.countP q := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.countP_cons]
    cases p i <;> cases q i <;> simp <;> omega

def col (i : Fin N) : Index := ⟨i.val%256,by omega⟩

def access (idx : Fin N → Index → Fin N) (ts : List Term) (j i : Fin N) :=
  ts.any fun e => decide (idx i (posAt (col i) e.1.val) = j)

def stride (idx : Fin N → Index → Fin N) :=
  ∀ i r, (idx i r).val = 256*(i.val/256)+r.val

theorem unique (idx : Fin N → Index → Fin N) (layout : stride idx)
    (a : Index) (i k : Fin N)
    (h : idx i (posAt (col i) a.val) = idx k (posAt (col k) a.val)) : i = k := by
  have v := congrArg Fin.val h
  rw [layout,layout] at v
  unfold posAt col at v
  dsimp only at v
  exact Fin.ext (by omega)

theorem cost (idx : Fin N → Index → Fin N) (layout : stride idx) (ts : List Term)
    (j : Fin N) : ((digits N).xs.filter (access idx ts j)).length ≤ ts.length := by
  rw [← List.countP_eq_length_filter]
  induction ts with
  | nil => simp [access]
  | cons e ts ih =>
    let p := fun i => decide (idx i (posAt (col i) e.1.val) = j)
    have one := once _ p (digits N).once (fun i k a b =>
      unique idx layout e.1 i k ((of_decide_eq_true a).trans (of_decide_eq_true b).symm))
    rw [show access idx (e::ts) j = fun i => p i || access idx ts j i from
      funext fun i => List.any_cons, List.length_cons]
    exact Nat.le_trans (unionCount _ _ _) (by omega)

theorem independent (idx : Index → Fin N) (ts : List Term)
    (q : Index) (j : Fin N) (x : Tuple N 8192) (v : Fin 8192)
    (off : ∀ e ∈ ts, idx (posAt q e.1.val) ≠ j) :
    action (lowPoly idx (replace x j v)) ts q = action (lowPoly idx x) ts q := by
  induction ts with
  | nil => simp only [action]
  | cons e ts ih =>
    have neq := off e (by simp)
    rw [actionCons _ q e ts,actionCons (lowPoly idx x) q e ts,
      ih (fun t ht => off t (List.mem_cons_of_mem _ ht))]
    have same : lowPoly idx (replace x j v) (posAt q e.1.val) =
        lowPoly idx x (posAt q e.1.val) := by simp only [lowPoly,replace,if_neg neq]
    rw [same]

theorem unchanged (idx : Fin N → Index → Fin N) (ts : List Term)
    (j i : Fin N) (off : access idx ts j i = false) (x : Tuple N 8192) (v : Fin 8192) :
    adjusted (idx i) (col i) ts (replace x j v) = adjusted (idx i) (col i) ts x := by
  have h (e : Term) (mem : e ∈ ts) : idx i (posAt (col i) e.1.val) ≠ j := by
    intro eq
    have hit : access idx ts j i = true :=
      List.any_eq_true.mpr ⟨e,mem,decide_eq_true eq⟩
    rw [off] at hit
    contradiction
  exact congrArg center (independent _ _ _ _ _ _ h)

#print axioms unique
#print axioms cost
#print axioms unchanged
end LatticePost.Completion.Variance
