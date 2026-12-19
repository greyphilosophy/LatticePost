import FiniteTable

/-! Simultaneous finite-buffer bounds. Multiply by the exact number of
    polynomial draws before rounding any bound to a power of two. -/
namespace LatticePost.Reference.Setup
open PointMass Stream Seeded Classical
noncomputable section
variable {w q n p a r cap den : Nat}

def stops (c : Codec w q) (t : Batch p n w) := indicator (¬full c t)

theorem covered (c : Codec w q) (t : Batch p n w) :
    stops c t ≤ total (digits p).xs (fun i => fails c 256 (t i)) := by
  unfold stops indicator
  split
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Nat.le_trans (Nat.le_of_eq ((fails_iff c 256 _).mpr hi).symm)
      (termLe _ (fun j => fails c 256 (t j)) ((digits p).all i))
  · exact Nat.zero_le _

theorem multiple (c : Codec w q) (k : Nat) (positive : 0 < r)
    (rate : base (miss c) r ≤ cap)
    (cert : cap^n * (p*den) ≤ w^n * r^(n+1-k)) :
    p * total (tuples n w).xs (fails c k) * den ≤ w^n := by
  let f := fails (n := n) c k
  have step (x : Tuple n w) : f x * r^(n+1-k) ≤ moment (miss c) r x := by
    have h := accounting c (List.ofFn x)
    rw [List.length_ofFn] at h
    unfold f fails asList moment
    split
    · rw [Nat.one_mul]
      apply Nat.pow_le_pow_right positive
      simp only at *
      omega
    · simp
  have h := monotone (tuples n w).xs step
  rw [← PointMass.scale,factor] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := n+1-k) positive)
  rw [Nat.mul_comm p,Nat.mul_assoc _ p den,Nat.mul_right_comm _ (p*den)]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans h (Nat.pow_le_pow_left rate n))) cert

theorem batch (c : Codec w q) (inputs : Space (Batch p n w) a) (hw : 0 < w)
    (positive : 0 < r) (rate : base (miss c) r ≤ cap)
    (cert : cap^n * (p*den) ≤ w^n * r^(n+1-256)) :
    total inputs.xs (stops c) * den ≤ a :=
  risk (digits p) inputs (tuples n w) (Nat.pow_pos hw) (fails c 256)
    (stops c) (covered c) den (multiple _ _ positive rate cert)

theorem short44Cap : base (miss short44) 44 ≤ 16 + 1*43 := by
  refine baseCap _ _ (by decide) (fun _ => (0 : Fin 1)) ?_
  intro x y hx hy _
  simp only [Stream.miss,short44] at hx hy
  split at hx
  · contradiction
  split at hy
  · contradiction
  exact Fin.ext (by omega)

theorem matrix44 (inputs : Space (Batch 16 341 16777216) a) :
    total inputs.xs (stops matrixWord) * 2^578 ≤ a :=
  batch matrixWord inputs (by decide) (by decide) matrixCap (by decide +kernel)

theorem matrix65 (inputs : Space (Batch 30 341 16777216) a) :
    total inputs.xs (stops matrixWord) * 2^577 ≤ a :=
  batch matrixWord inputs (by decide) (by decide) matrixCap (by decide +kernel)

theorem small44 (inputs : Space (Batch 8 1000 16) a) :
    total inputs.xs (stops short44) * 2^2181 ≤ a :=
  batch short44 inputs (by decide) (by decide) short44Cap (by decide +kernel)

theorem small65 (inputs : Space (Batch 11 1000 16) a) :
    total inputs.xs (stops shortWord) * 2^277 ≤ a :=
  batch shortWord inputs (by decide) (by decide) shortCap (by decide +kernel)

#print axioms matrix44
#print axioms matrix65
#print axioms small44
#print axioms small65
end
end LatticePost.Reference.Setup
