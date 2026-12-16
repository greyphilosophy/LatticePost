import Coverage

/-! Distinct preimages of a fixed translate give distinct admissible
    witnesses of the polynomial self-target relation. This argument
    proves existence only and does not give an efficient solver. -/
namespace LatticePost.Density
open Classical PointMass ClassicalGame Transform Bounds Forgery Fork Fork.Ideal
noncomputable section
set_option exponentiation.threshold 40000

open Direct
open scoped Lean.Grind

private theorem scatter {X Y Z : Type} {n : Nat} (xs : Space X n)
    (f g : X → Y) (out : X → X → Z) (ok : Z → Prop)
    (valid : ∀ x y, f x = g y → ok (out x y))
    (inj : ∀ x y z, out x y = out x z → y = z) (k : Nat)
    (many : k*n < corr xs.xs f g) :
    ∃ items : List Z, items.Nodup ∧ k < items.length ∧ ∀ o ∈ items, ok o := by
  have select : ∃ x, k < total xs.xs (fun y => bit (f x = g y)) := by
    apply Classical.byContradiction
    intro h
    have b := boundSum xs.xs (fun x => total xs.xs (fun y => bit (f x = g y)))
      k (fun x => Nat.le_of_not_lt (fun lt => h ⟨x,lt⟩))
    rw [xs.size,Nat.mul_comm] at b
    exact Nat.not_lt_of_ge b many
  obtain ⟨x,hx⟩ := select
  let keep := fun y => decide (f x = g y)
  have count (ys : List X) :
      (ys.filter keep).length = total ys (fun y => bit (f x = g y)) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.filter_cons,total]
      split
      · next h =>
        have e : f x = g y := of_decide_eq_true h
        rw [List.length_cons,ih,Nat.add_comm,bit,if_pos e]
      · next h =>
        have ne : f x ≠ g y := fun eq => h (decide_eq_true eq)
        rw [ih,bit,if_neg ne,Nat.zero_add]
  refine ⟨(xs.xs.filter keep).map (out x),?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    exact (xs.once.filter keep).imp (fun ne e => ne (inj x _ _ e))
  · rw [List.length_map,count]
    exact hx
  · intro o mem
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    exact valid x y (of_decide_eq_true (List.mem_filter.mp hy).2)

abbrev Pt := Source W U

def dz (x y : Pt) : Vector := fun i => (x.1 i).val - ((y.1 i).val : Int)
def du (x y : Pt) : Full :=
  fun r i => (x.2 (output r i)).val - ((y.2 (output r i)).val : Int)

def witness (i : Input) (v : Output) (x y : Pt) : Offer :=
  (⟨i,du x y,dz x y,encodeWord v⟩,v)

private theorem separate (i : Input) (v : Output) (x y z : Pt)
    (e : witness i v x y = witness i v x z) : y = z := by
  apply Prod.ext
  · funext j
    have eq := congrArg (fun o : Offer => o.1.z j) e
    simp only [witness,dz] at eq
    apply Fin.ext
    omega
  · funext j
    let r : Row := ⟨j.val/256,by omega⟩
    let k : Index := ⟨j.val%256,by omega⟩
    have atJ : output r k = j := by apply Fin.ext; simp only [output,r,k]; omega
    have eq := congrArg (fun o : Offer => o.1.u r k) e
    simp only [witness,du,atJ] at eq
    apply Fin.ext
    omega

theorem short (i : Input) (v : Output) (x y : Pt) :
    Short (witness i v x y).1 ∧ ResponseBound (dz x y) := by
  have z : ResponseBound (dz x y) := by
    intro j
    unfold dz
    have h : W = 524092 := rfl
    omega
  refine ⟨⟨?_,?_,?_⟩,z⟩
  · intro r j
    simp only [witness,du]
    have h : U = 724482 := rfl
    omega
  · intro j
    simp only [witness]
    have := z j
    omega
  · have h : Bounded unitPoly 1 := by intro j; unfold unitPoly; split <;> omega
    intro j
    have := actionBound _ _ h (encodeWord v) j
    simp only [witness]
    omega

private theorem linear (a : Matrix) (x y : Pt) (r : Row) :
    coeffs a r (reduce (dz x y)) = fun j => coeffs a r x.1 j - coeffs a r y.1 j := by
  apply Transform.injective
  funext j
  unfold coeffs
  rw [transformSub,forwardInverse,forwardInverse,forwardInverse]
  apply congrFun (dotSub a r _ _ _ ?_) j
  intro c
  funext k
  apply Fin.ext
  simp only [maskPoly,reduce,dz,residue,Fin.sub_def]
  omega

private theorem scalar (a b : F) (x y c d : Int)
    (e : residue ((a.val:Int)+x) = residue (d-c) + residue ((b.val:Int)+y)) :
    (x-y + ((a-b).val:Int)+c)%8380417 = d%8380417 := by
  have h := congrArg Fin.val e
  simp only [Fin.add_def,residue] at h
  simp only [Fin.sub_def]
  omega

private theorem flatAt (x : Full) (r : Row) (j : Index) :
    flatten x (output r j) = x r j := by
  have rr : (⟨(output r j).val/256,by omega⟩ : Row) = r := by
    apply Fin.ext; simp only [output]; omega
  have jj : (⟨(output r j).val%256,by omega⟩ : Index) = j := by
    apply Fin.ext; simp only [output]; omega
  unfold flatten
  rw [rr,jj]

theorem admissible (a : Matrix) (b : Relation) (i : Input) (v : Output) (x y : Pt)
    (eq : value a x = translate (rhs b i.2 v) (value a y)) :
    Admissible a b (witness i v x y) := by
  refine ⟨rfl,(short i v x y).1,?_⟩
  intro r j
  have e := congrFun eq (output r j)
  simp only [value,translate,rhs,flatAt,imageAt] at e
  change ((du x y r j + ((coeffs a r (reduce (dz x y)) j).val:Int) +
    action (Recovery.full b r) (encodeWord v).val j) % 8380417 =
    (523776 * ((i.2 (output r j)).val:Int)) % 8380417)
  rw [linear a x y r]
  exact scalar (coeffs a r x.1 j) (coeffs a r y.1 j)
    (x.2 (output r j)).val (y.2 (output r j)).val _ _ e

/-- For this one matrix the same conclusion holds for every sixth
    column and every label, even after fixing the entire oracle. -/
theorem everyReply (a : Matrix) (good : ¬ heavy a) (b : Relation) (i : Input)
    (v : Output) :
    ∃ items : List Offer, items.Nodup ∧ 2^18893 < items.length ∧
      ∀ o ∈ items, Direct.judge a b o = some (i,v) ∧ ResponseBound o.1.z := by
  refine scatter (sources W U) (value a) (translate (rhs b i.2 v) ∘ value a)
    (witness i v) _ ?_ (separate i v) _ (manyPairs a good (rhs b i.2 v))
  intro x y h
  exact ⟨by rw [Direct.judge,if_pos (admissible a b i v x y h)]; rfl,(short i v x y).2⟩

/-- For a fixed oracle these witnesses match its value at the
    actual syndrome. A query to the input is still required for credit. -/
theorem allLabels (a : Matrix) (good : ¬ heavy a) (b : Relation) (i : Input) (j : Direct.J) :
    ∃ items : List Offer, items.Nodup ∧ 2^18893 < items.length ∧
      ∀ o ∈ items, o.1.input = i ∧ Admissible a b o ∧
        j (o.1.input.1,Direct.syndrome a b o.1) = o.2 ∧ ResponseBound o.1.z := by
  obtain ⟨xs,nd,sz,ok⟩ := everyReply a good b i (j (Direct.label i))
  refine ⟨xs,nd,sz,?_⟩
  intro o mem
  obtain ⟨pass,z⟩ := ok o mem
  unfold Direct.judge at pass
  split at pass
  · next adm =>
    have e := Option.some.inj pass
    have x : o.1.input = i := congrArg Prod.fst e
    have y : o.2 = j (Direct.label i) := congrArg Prod.snd e
    refine ⟨x,adm,?_,z⟩
    rw [← Direct.equation a b o adm,x]
    exact y.symm
  · contradiction

#print axioms short
#print axioms admissible
#print axioms everyReply
#print axioms allLabels

end
end LatticePost.Density
