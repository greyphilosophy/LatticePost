import UniformCells
import CompletionRank

/-! Replace selected entries of a uniform array by auxiliary digits.
    If the omitted entries are determined by an observation, this
    change of variables proves the full joint law of the observation. -/
namespace LatticePost.Completion
open PointMass
open ClassicalGame (prodSum reindex scaleL)
open Classical
noncomputable section
variable {J Y : Type} {D b k : Nat}

def aside (atSlot : J → Fin D) (x y : Tuple D b) :=
  ∀ i, (∀ j, atSlot j ≠ i) → x i = y i

def overwrite (atSlot : J → Fin D) (x : Tuple D b) (aux : J → Fin b) : Tuple D b :=
  fun i => if h : ∃ j, atSlot j = i then aux (choose h) else x i

theorem overwrote (atSlot : J → Fin D) (inj : ∀ i j, atSlot i = atSlot j → i = j)
    (x : Tuple D b) (aux : J → Fin b) (j : J) :
    overwrite atSlot x aux (atSlot j) = aux j := by
  have h : ∃ i, atSlot i = atSlot j := ⟨j,rfl⟩
  rw [overwrite,dif_pos h,inj _ _ (choose_spec h)]

theorem distinct (atSlot : J → Fin D) (inj : ∀ i j, atSlot i = atSlot j → i = j)
    (encode : Y → J → Fin b) (unique : ∀ a c, encode a = encode c → a = c)
    {x y : Tuple D b} {u v : Y}
    (e : overwrite atSlot x (encode u) = overwrite atSlot y (encode v)) :
    aside atSlot x y ∧ u = v := by
  constructor
  · intro i rest
    have miss : ¬∃ j, atSlot j = i := fun ⟨j,h⟩ => rest j h
    have h := congrFun e i
    simp only [overwrite,dif_neg miss] at h
    exact h
  · apply unique
    funext j
    rw [← overwrote atSlot inj x (encode u) j,← overwrote atSlot inj y (encode v) j,e]

theorem oneFiber (atSlot : J → Fin D) (inj : ∀ i j, atSlot i = atSlot j → i = j)
    (ys : Space Y k) (encode : Y → J → Fin b) (unique : ∀ a c, encode a = encode c → a = c)
    (bad : Tuple D b → Prop) [DecidablePred bad]
    (recover : ∀ x y, bad x → bad y → aside atSlot x y → x = y) :
    k * total (tuples D b).xs (fun x => bit (bad x)) ≤ b^D := by
  let xs := tuples D b
  let code := fun p : Tuple D b × Y => overwrite atSlot p.1 (encode p.2)
  have h : total (product xs ys).xs (fun p => bit (bad p.1)) ≤ b^D := by
    refine projection _ (product xs ys).once _ (by intro p; dsimp only [bit]; split <;> decide)
      xs code ?_
    intro p q hp hq eq
    have e := distinct atSlot inj encode unique eq
    refine Prod.ext (recover _ _ ?_ ?_ e.1) e.2
    · apply Classical.byContradiction
      intro missing
      simp [bit,missing] at hp
    · apply Classical.byContradiction
      intro missing
      simp [bit,missing] at hq
  rw [prodSum] at h
  change total xs.xs (fun x => total ys.xs (fun _ => bit (bad x))) ≤ b^D at h
  simp only [constant,ys.size] at h
  rw [scaleL]
  exact h

theorem jointLaw (atSlot : J → Fin D) (inj : ∀ i j, atSlot i = atSlot j → i = j)
    (ys : Space Y k) (encode : Y → J → Fin b) (unique : ∀ a c, encode a = encode c → a = c)
    (observe : Tuple D b → Y)
    (recover : ∀ x y, observe x = observe y → aside atSlot x y → x = y)
    (test : Y → Nat) :
    k * total (tuples D b).xs (fun x => test (observe x)) = b^D * total ys.xs test := by
  let a := product (tuples D b) ys
  let f := fun p : Tuple D b × Y => (overwrite atSlot p.1 (encode p.2),observe p.1)
  have one : ∀ p q, f p = f q → p = q := by
    intro p q eq
    have e := distinct atSlot inj encode unique (congrArg Prod.fst eq)
    exact Prod.ext (recover _ _ (congrArg Prod.snd eq) e.1) e.2
  let g := fun y => choose (Transform.finiteOnto a f one y)
  have right (y) : f (g y) = y := choose_spec (Transform.finiteOnto a f one y)
  have h := reindex a f g (fun p => one _ _ (right (f p))) right (fun p => test p.2)
  rw [prodSum,prodSum] at h
  simp only [f,constant,ys.size,(tuples D b).size] at h
  rw [scaleL]
  exact h

#print axioms oneFiber
#print axioms jointLaw
end
end LatticePost.Completion
