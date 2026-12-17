import DenseWitnesses

/-! A limit on proofs that count oracle queries alone. The abstract
    plan has no restriction on the size or computation of continuations.
    Its existence says nothing about how to evaluate one efficiently. -/
namespace LatticePost.Density
open Classical PointMass ClassicalGame Transform Bounds Forgery Fork Fork.Ideal
noncomputable section
set_option exponentiation.threshold 40000

private theorem perfect {X S Y Z V : Type} {m d : Nat}
    (ss : Space S m) (ys : Space Y d) (label : X → Z)
    (judge : V → Option (X × Y)) (x : X)
    (h : ∀ y, ∃ v, judge v = some (x,y)) :
    ∃ p : Bridge.Plan X S Y V 1 1, ∀ j : Z → Y,
      Bridge.direct judge ss ys label j p Bridge.empty = Bridge.volume m d 1 1 := by
  let pick := fun y => Classical.choose (h y)
  have pass (y : Y) : judge (pick y) = some (x,y) := Classical.choose_spec (h y)
  refine ⟨.read x (fun s => .expand s (fun y => .stop (some (pick y)))),?_⟩
  intro j
  simp [Bridge.direct,Bridge.checkJ,Bridge.seen,Bridge.empty,Bridge.hit,
    Bridge.lookup,Bridge.put,Bridge.volume,pass,bit,constant,ss.size,ys.size,
    Nat.mul_assoc]

/-- The quantifier on the plan precedes the one on the oracle.
    This is the unrestricted polynomial problem, not a signing client. -/
theorem queryLimit (a : Matrix) (good : ¬ heavy a) (b : Relation) (i : Input) :
    ∃ p : Direct.Plan 1 1, ∀ j : Direct.J,
      Bridge.direct (Direct.judge a b) seeds outputs Direct.label j p Bridge.empty =
        Bridge.volume M D 1 1 := by
  apply perfect seeds outputs Direct.label (Direct.judge a b) i
  intro y
  obtain ⟨xs,_,sz,ok⟩ := everyReply a good b i y
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil xs (List.ne_nil_of_length_pos
    (Nat.lt_of_le_of_lt (Nat.zero_le _) sz))
  exact ⟨v,(ok v hv).1⟩

def fullScore (a : Matrix) : Prop :=
  ∀ b : Relation, ∃ p : Direct.Plan 1 1, ∀ j : Direct.J,
    Bridge.direct (Direct.judge a b) seeds outputs Direct.label j p Bridge.empty =
      Bridge.volume M D 1 1

private theorem missing {P : Prop} {x y : Nat} (h : ¬ 3*x ≤ 2*y → P) :
    bit (¬ P) ≤ bit (3*x ≤ 2*y) := by
  by_cases e : 3*x ≤ 2*y
  · rw [bit,bit,if_pos e]
    split <;> decide
  · rw [bit,if_neg (not_not.mpr (h e))]
    exact Nat.zero_le _

/-- A bound on the fraction of matrices lacking such plans for
    even one public column. There is no bound here on plan size. -/
theorem queryOnly :
    total setups.xs (fun a => bit (¬ fullScore a)) * 2^64 < setups.xs.length := by
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) failure
  unfold exceptions
  apply monotone
  intro a
  exact missing (fun good b => queryLimit a good b (fun _ => 0,fun _ => 0))

#print axioms queryLimit
#print axioms queryOnly

end
end LatticePost.Density
