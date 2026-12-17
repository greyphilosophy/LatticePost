import RoundLift

/-! Statistical separation survives publication of only the rounded column.
    The event below is mathematical set membership. Its definition gives
    no bound on the cost of deciding it. -/
namespace LatticePost.PublicSupport
open Classical PointMass ClassicalGame Transform Bounds Ordinary
noncomputable section
set_option exponentiation.threshold 42000

def inImage (a : Matrix) (p : Public) : Nat :=
  bit (∃ x, compress (Recovery.sampleRelation a x) = p)

theorem everyKey (a : Matrix) (x : Witness) :
    inImage a (compress (Recovery.sampleRelation a x)) = 1 := by
  exact if_pos ⟨x,rfl⟩

private def offset (v : F) : Fin 8192 :=
  ⟨v.val - first (bucket v),by
    have h := (cell v (bucket v)).mp rfl
    have max : span (bucket v) ≤ 8192 := by
      unfold span
      split <;> try split
      all_goals omega
    omega⟩

private theorem recover (v w : F) (eq : bucket v = bucket w) (off : offset v = offset w) :
    v = w := by
  have hv := (cell v (bucket w)).mp eq
  have hw := (cell w (bucket w)).mp rfl
  have same := congrArg Fin.val off
  simp only [offset,eq] at same
  apply Fin.ext
  omega

/-- Count the full uniform inputs that round into the structured
    public support. Neither injectivity nor equal cell sizes is assumed. -/
theorem count (a : Matrix) :
    total columns.xs (fun t => inImage a (compress t)) ≤ 9^2816 * 8192^1536 := by
  let pick (p : Public) : Witness :=
    if h : ∃ x, compress (Recovery.sampleRelation a x) = p then Classical.choose h else fun _ => 0
  have hit (p : Public) (ok : inImage a p ≠ 0) :
      compress (Recovery.sampleRelation a (pick p)) = p := by
    unfold pick
    split
    · rename_i h; exact Classical.choose_spec h
    · rename_i h; simp [inImage,bit,h] at ok
  let code (t : Relation) := (pick (compress t),fun i => offset (t i))
  refine projection _ columns.once _ ?_ (product (tuples 2816 9) (tuples 1536 8192)) code ?_
  · intro t; unfold inImage bit; split <;> omega
  · intro t u ht hu same
    have h : compress t = compress u := (hit _ ht).symm.trans
      ((congrArg (fun x => compress (Recovery.sampleRelation a x)) (congrArg Prod.fst same)).trans
        (hit _ hu))
    funext i
    exact recover _ _ (congrFun h i) (congrFun (congrArg Prod.snd same) i)

theorem separation (a : Matrix) :
    (∀ x, inImage a (compress (Recovery.sampleRelation a x)) = 1) ∧
      total columns.xs (fun t => inImage a (compress t)) * 2^6431 < columns.xs.length := by
  refine ⟨everyKey a,?_⟩
  rw [columns.size]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (count a)) (by decide +kernel)

#print axioms everyKey
#print axioms count
#print axioms separation
end
end LatticePost.PublicSupport
