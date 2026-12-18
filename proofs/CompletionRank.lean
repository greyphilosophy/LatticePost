import ChallengeProduct

/-! The two-coordinate short polynomial count, the single-coordinate box
    count and the rank-two pivot argument in the expanded setup. -/
namespace LatticePost.Completion
open Transform PointMass
open scoped Lean.Grind
noncomputable section

theorem halfway (j : Index) :
    root j ^ 128 * root j ^ 128 = -1 := by
  rw [← Lean.Grind.Semiring.pow_add]
  exact rootPower j

/-- Every short-coefficient difference is in [-8,8] in both modes. -/
private theorem noSquare :
    ∀ i j : Fin 17, let x := residue (i.val-8 : Int)
                    let y := residue (j.val-8 : Int)
                    x*x + y*y = 0 → i.val = 8 ∧ j.val = 8 := by decide +kernel

theorem shortUnique (j : Index) (x y a b : Int)
    (hx : -4 ≤ x ∧ x ≤ 4) (hy : -4 ≤ y ∧ y ≤ 4)
    (ha : -4 ≤ a ∧ a ≤ 4) (hb : -4 ≤ b ∧ b ≤ 4)
    (eq : residue x + root j ^ 128 * residue y = residue a + root j ^ 128 * residue b) :
    x = a ∧ y = b := by
  have squares : residue (x-a)*residue (x-a) + residue (y-b)*residue (y-b) = 0 := by
    rw [ClassicalGame.residueSub,ClassicalGame.residueSub]
    have h := halfway j
    generalize root j ^ 128 = r at h eq ⊢
    have scaled : residue x - residue a = -(r * (residue y - residue b)) := by grind -cutsat
    rw [scaled]
    grind -cutsat
  let i : Fin 17 := ⟨(x-a+8).toNat,by omega⟩
  let k : Fin 17 := ⟨(y-b+8).toNat,by omega⟩
  have cert := noSquare i k
  dsimp only at cert
  rw [show (i.val : Int)-8 = x-a by dsimp [i]; omega,
    show (k.val : Int)-8 = y-b by dsimp [k]; omega] at cert
  have h := cert squares
  dsimp only [i,k] at h
  omega

theorem single {X : Type} {n : Nat} (a : Space X n) (f : X → F)
    (target : F) (unique : ∀ x y, f x = f y → x = y) :
    total a.xs (fun x => bit (f x = target)) ≤ 1 := by
  refine projection _ a.once _ (fun x => by unfold bit; split <;> decide)
    (digits 1) (fun _ => 0) ?_
  intro x y hx hy _
  unfold bit at hx hy
  split at hx <;> split at hy <;> try contradiction
  rename_i left right
  exact unique x y (left.trans right.symm)

/-- Fix all other coefficients and their contribution p. In particular
    this count does not average over the other 254 coefficients. -/
theorem twoDigits (j : Index) (p target : F) (eta : Nat) (bound : eta ≤ 4) :
    let choices := digits (2*eta+1)
    total (product choices choices).xs (fun t =>
      bit (p + (residue (t.1.val-(eta : Int)) +
        root j ^ 128 * residue (t.2.val-(eta : Int))) = target)) ≤ 1 := by
  dsimp only
  apply single
  rintro ⟨x,y⟩ ⟨a,b⟩ eq
  dsimp only at eq
  have cancelAdd (u v : F) (e : p+u=p+v) : u=v := by grind -cutsat
  have diff := shortUnique j _ _ _ _ (by omega) (by omega) (by omega) (by omega) (cancelAdd _ _ eq)
  apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega

theorem boxDigit (p target : F) (lo : Int) (w : Nat) (limit : w ≤ 8380417) :
    total (digits w).xs (fun x => bit (p + residue (lo+x.val) = target)) ≤ 1 := by
  apply single
  intro x y eq
  have same : residue (lo+x.val) = residue (lo+y.val) := by grind -cutsat
  have parts := congrArg Fin.val same
  simp only [residue] at parts
  apply Fin.ext; omega

def pivot (a b c d u v : F) (t : F × F) :=
  (u + a*t.1 + b*t.2, v + c*t.1 + d*t.2)

theorem pivotInjective {a b c d : F} (rank : a*d ≠ b*c)
    (u v : F) (x y : F × F) (eq : pivot a b c d u v x = pivot a b c d u v y) :
    x = y := by
  have hi := congrArg Prod.fst eq
  have lo := congrArg Prod.snd eq
  dsimp only [pivot] at hi lo
  have det : a*d-b*c ≠ 0 := by grind -cutsat
  apply Prod.ext <;> apply Transform.cancel det <;> grind -cutsat

/-- Conditioned on rank two, the two independent pivot entries give
    exactly the uniform pair, for every test and all fixed offsets. -/
theorem uniformPair {a b c d : F} (rank : a*d ≠ b*c)
    (u v : F) (test : F × F → Nat) :
    let fs := digits 8380417
    total (product fs fs).xs (fun t => test (pivot a b c d u v t)) =
      total (product fs fs).xs test := by
  let fs := digits 8380417
  let f := pivot a b c d u v
  have inj : ∀ x y, f x = f y → x = y := pivotInjective rank u v
  let g := fun y => Classical.choose (finiteOnto (product fs fs) f inj y)
  have right (y) : f (g y) = y := Classical.choose_spec (finiteOnto (product fs fs) f inj y)
  exact ClassicalGame.reindex (product fs fs) f g (fun x => inj _ _ (right (f x))) right test

#print axioms halfway
#print axioms twoDigits
#print axioms boxDigit
#print axioms uniformPair
end
end LatticePost.Completion
