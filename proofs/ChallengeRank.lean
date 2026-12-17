import TargetSupport

/-! Conditional on the stated bound on zero frequencies, count the
    public columns for which two replies can share a response z.
    The number-theoretic input is isolated in FewZeros. -/
namespace LatticePost.ListBound
open Classical PointMass ClassicalGame Transform Bounds Forgery Fork Fork.Ideal
open scoped Lean.Grind
noncomputable section
set_option exponentiation.threshold 40000

def diff (x y : Output) (j : Index) : F :=
  factor j (encodeWord x).val - factor j (encodeWord y).val

def quietAt (x y : Output) := (digits 256).xs.filter fun j => decide (diff x y j = 0)

/-- External input from Nguyen, Lemma 3.2, with m=43. -/
def FewZeros : Prop := ∀ x y, x ≠ y → (quietAt x y).length ≤ 42

def effect (b : Relation) (x y : Output) (r : Row) : Signed := fun i =>
  action (Recovery.full b r) (encodeWord x).val i -
  action (Recovery.full b r) (encodeWord y).val i

def close (b : Relation) (x y : Output) : Prop :=
  ∀ r i, -1448962 ≤ center (effect b x y r i) ∧ center (effect b x y r i) ≤ 1448962

theorem shared (a : Matrix) (b : Relation) (o p : Direct.Offer)
    (s : Direct.Admissible a b o) (t : Direct.Admissible a b p)
    (input : o.1.input = p.1.input) (z : o.1.z = p.1.z) : close b o.2 p.2 := by
  intro r i
  have h := s.2.2 r i
  have k := t.2.2 r i
  rw [input,z,s.1] at h
  rw [t.1] at k
  have l := s.2.1.1 r i
  have m := t.2.1.1 r i
  unfold center effect
  omega

private theorem spec (b : Relation) (x y : Output) (r : Row) (j : Index) :
    spectrum (effect b x y r) j = diff x y j * spectrum (Recovery.full b r) j := by
  unfold effect diff
  rw [subSpec,actionSpec,actionSpec]
  grind -cutsat

private theorem whenZero (x y : Output) (j : Index) :
    j ∈ quietAt x y ↔ diff x y j = 0 := by
  simp only [quietAt,List.mem_filter,(digits 256).all j,true_and,decide_eq_true_eq]

private def narrow (s : Int) : Fin 2897925 :=
  ⟨(center s + 1448962).toNat % 2897925, Nat.mod_lt _ (by decide)⟩

private theorem narrowEq {v w : Int}
    (p : -1448962 ≤ center v ∧ center v ≤ 1448962)
    (q : -1448962 ≤ center w ∧ center w ≤ 1448962)
    (eq : narrow v = narrow w) : residue v = residue w := by
  have h := congrArg Fin.val eq
  simp only [narrow] at h
  have c : center v = center w := by omega
  apply Fin.ext
  unfold center at c
  simp only [residue]
  omega

private theorem rowEq (x y : Output) (b t : Relation) (r : Row)
    (hb : close b x y) (ht : close t x y)
    (kept : ∀ j ∈ quietAt x y, spectrum (Recovery.full b r) j = spectrum (Recovery.full t r) j)
    (high : ∀ i : Index, (quietAt x y).length ≤ i.val →
      narrow (effect b x y r i) = narrow (effect t x y r i)) :
    Recovery.full b r = Recovery.full t r := by
  have eq : liftPoly (effect b x y r) = liftPoly (effect t x y r) := by
    apply determine _ _ (quietAt x y) (List.Pairwise.filter _ (digits 256).once)
      (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (digits 256).size))
    · intro j hj
      change spectrum _ j = spectrum _ j
      rw [spec,spec,(whenZero x y j).mp hj]
      grind -cutsat
    · intro i hi
      exact narrowEq (hb r i) (ht r i) (high i hi)
  have e : liftPoly (Recovery.full b r) = liftPoly (Recovery.full t r) := by
    apply Transform.injective
    funext j
    by_cases hj : j ∈ quietAt x y
    · exact kept _ hj
    apply cancel (a := diff x y j) (fun z => hj ((whenZero x y j).mpr z))
    have m := congrArg (fun f => transform f j) eq
    change spectrum (effect b x y r) j = spectrum (effect t x y r) j at m
    rw [spec,spec] at m
    exact m
  funext i
  have h := congrArg Fin.val (congrFun e i)
  simp only [liftPoly,residue,Recovery.full] at h
  unfold Recovery.full
  omega

/-- Encode each row by its unconstrained frequencies of b and the
    high coefficients of its small image. This uses the actual column
    in coefficient order, with no scalar independence assumption. -/
theorem columnCount (x y : Output) :
    total Density.targets.xs (fun b => bit (close b x y)) ≤
      8380417^(6*(quietAt x y).length) * 2897925^(6*(256-(quietAt x y).length)) := by
  let d := (quietAt x y).length
  let block := fun r : Row => (quietAt x y).map (Prod.mk r)
  have size := across (digits 6).xs block d (fun _ => List.length_map _)
  rw [(digits 6).size] at size
  obtain ⟨keep,cover⟩ := selector _ size
  obtain ⟨read,high⟩ := upper (Prod.mk (α := Row) (β := Index)) d
  let code := fun b : Relation =>
    (fun k => spectrum (Recovery.full b (keep k).1) (keep k).2,
     fun k => narrow (effect b x y (read k).1 (read k).2))
  apply projection Density.targets.xs Density.targets.once _ (fun _ => by
    unfold bit; split <;> decide)
    (product (tuples (6*d) 8380417) (tuples (6*(256-d)) 2897925)) code
  intro b t hb ht eq
  have same : Recovery.full b = Recovery.full t := by
    funext r
    apply rowEq x y b t r (by simpa [bit] using hb) (by simpa [bit] using ht)
    · intro j hj
      obtain ⟨k,hk⟩ := cover (r,j) (List.mem_flatMap.mpr
        ⟨r,(digits 6).all r,List.mem_map.mpr ⟨j,hj,rfl⟩⟩)
      have e := congrFun (congrArg Prod.fst eq) k
      simpa only [code,hk] using e
    · intro i hi
      obtain ⟨k,hk⟩ := high r i hi
      have e := congrFun (congrArg Prod.snd eq) k
      simpa only [code,hk] using e
  simpa only [Recovery.flatFull] using congrArg Recovery.flattenRelation same

#print axioms shared
#print axioms columnCount

end
end LatticePost.ListBound
