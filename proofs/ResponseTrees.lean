import ResponseLists

/-! Sum the prior-list bound over a tree of fresh independent replies.
    Fix the public instance and all coins except these replies. The
    continuation may depend on the entire history. Repeats use the
    earlier reply and its original list, so add no node to this tree. -/
namespace LatticePost.ListBound
open Classical PointMass ClassicalGame Transform Bounds Forgery Fork Fork.Ideal
noncomputable section
set_option exponentiation.threshold 40000

variable {X Y Z : Type} {d q l : Nat}

/-- The indices cap the number of fresh replies and the total number
    of listed vectors on a path. Unused budget is allowed at a leaf. -/
inductive Tree (X Y Z : Type) : Nat → Nat → Type where
  | stop {q l} : Tree X Y Z q l
  | ask {q l} (x : X) (zs : List Z) (next : Y → Tree X Y Z q l) :
      Tree X Y Z (q+1) (zs.length+l)

variable (ys : Space Y d) (event : X → Y → Z → Prop)

/-- Score an entire path as soon as any list fits. Unused draws
    are padded to give denominator d^q for every path. -/
def hits : {q l : Nat} → Tree X Y Z q l → Nat
  | _,_,.stop => 0
  | q+1,_,.ask x zs next => total ys.xs fun y =>
      if existsIn zs (event x) y then d^q else hits (next y)

private theorem adaptive (small : ∀ x zs,
    total ys.xs (fun y => bit (existsIn zs (event x) y)) ≤ zs.length)
    (t : Tree X Y Z q l) : hits ys event t * d ≤ l * d^q := by
  induction t with
  | stop => simp [hits]
  | @ask q l x zs next ih =>
    let ok := existsIn zs (event x)
    have each (y : Y) :
        (if ok y then d^q else hits ys event (next y)) * d ≤
          bit (ok y) * (d^q*d) + l*d^q := by
      by_cases e : ok y
      · simp [bit,e]
      · simpa only [if_neg e,bit,Nat.zero_mul,Nat.zero_add] using ih y
    have h := monotone ys.xs each
    rw [← scale,plus,← scale,constant,ys.size] at h
    apply Nat.le_trans h
    apply Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (small x zs)) _)
    rw [Nat.add_mul,Nat.pow_succ,Nat.mul_left_comm d l,Nat.mul_comm d (d^q)]
    exact Nat.le_refl _

/-- The fresh labels, lists and stopping time may depend on previous
    replies. The right-hand side gives l/D after normalization. -/
theorem listTree (a : Matrix) (b : Relation) (good : ¬ exceptional b)
    (t : Tree Input Output Vector q l) :
    hits Density.wordSpace (fits a b) t * D ≤ l * D^q :=
  adaptive Density.wordSpace (fits a b) (listCount a b good) t

private theorem maxScore (t : Tree X Y Z q l) : hits ys event t ≤ d^q := by
  induction t with
  | stop => simp [hits]
  | @ask q l x zs next ih =>
    rw [hits]
    have size : d^(q+1) = ys.xs.length*d^q := by
      rw [ys.size,Nat.pow_succ,Nat.mul_comm]
    rw [size]
    apply boundSum
    intro y
    split
    · exact Nat.le_refl _
    · exact ih y

private theorem average {B : Type} {n k m : Nat} (xs : Space B n) (bad : B → Prop)
    (rare : total xs.xs (fun b => bit (bad b))*k < n)
    (win : B → Nat) (bound : ∀ b, win b ≤ m)
    (small : ∀ b, ¬ bad b → win b*d ≤ l*m) :
    total xs.xs win * d * k ≤ n * (l*k+d) * m := by
  have each (b : B) : win b*d ≤ l*m + bit (bad b)*(d*m) := by
    by_cases h : bad b
    · rw [bit,if_pos h,Nat.one_mul,Nat.mul_comm d m]
      exact Nat.le_trans (Nat.mul_le_mul_right d (bound b)) (Nat.le_add_left _ _)
    · simpa [bit,h] using small b h
  have h := monotone xs.xs each
  rw [← scale,plus,constant,xs.size,← scale] at h
  apply Nat.le_trans (Nat.mul_le_mul_right k h)
  rw [Nat.add_mul,Nat.mul_right_comm _ (d*m) k]
  apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right (d*m) (Nat.le_of_lt rare)) _)
  rw [Nat.mul_add n,Nat.add_mul]
  exact Nat.le_of_eq (by ac_rfl)

/-- Average over the uniform public column. For each column the list
    tree and its public inputs can be different. Normalize the score by the
    number of columns and D^q to obtain l/D + 2^-1515 as a probability. -/
theorem listAverage (rank : FewZeros) (a : Matrix)
    (plans : Relation → Tree Input Output Vector q l) :
    total Density.targets.xs (fun b => hits Density.wordSpace (fits a b) (plans b)) *
      D * 2^1515 ≤ 8380417^1536 * (l*2^1515 + D) * D^q :=
  average Density.targets exceptional (columnException rank)
    (fun b => hits Density.wordSpace (fits a b) (plans b))
    (fun b => maxScore _ _ (plans b)) (fun b good => listTree a b good (plans b))

#print axioms listTree
#print axioms listAverage

end
end LatticePost.ListBound
