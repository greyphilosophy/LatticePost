import ChallengeRank

/-! Conditional bound for lists of responses fixed before a fresh
    uniform oracle reply. No such list restriction holds in general. -/
namespace LatticePost.ListBound
open Classical PointMass ClassicalGame Transform Bounds Forgery Fork Fork.Ideal
noncomputable section
set_option exponentiation.threshold 40000

def existsIn {X Y : Type} (ys : List Y) (p : X → Y → Prop) (x : X) :=
  ∃ y ∈ ys, p x y

private theorem union {X Y : Type} (xs : List X) (ys : List Y) (p : X → Y → Prop)
    (k : Nat) (each : ∀ y, total xs (fun x => bit (p x y)) ≤ k) :
    total xs (fun x => bit (existsIn ys p x)) ≤ ys.length*k := by
  have h (x : X) :
      bit (existsIn ys p x) ≤ total ys (fun y => bit (p x y)) := by
    by_cases e : ∃ y ∈ ys, p x y
    · obtain ⟨y,hy,ok⟩ := e
      apply Nat.le_trans _ (termLe ys (fun y => bit (p x y)) hy)
      change bit _ ≤ bit (p x y)
      unfold bit
      rw [if_pos ok]
      split <;> decide
    · simp [bit,existsIn,e]
  apply Nat.le_trans (monotone xs h)
  rw [commute]
  exact boundSum ys _ k each

def conflict (t : Relation) (p : Output × Output) := p.1 ≠ p.2 ∧ close t p.1 p.2

abbrev exceptional := existsIn (product Density.wordSpace Density.wordSpace).xs conflict

private def cap := 8380417^252 * 2897925^1284

private theorem scaleBound (d : Nat) (le : d ≤ 42) :
    8380417^(6*d) * 2897925^(6*(256-d)) ≤ cap := by
  rw [show 6*(256-d) = (252-6*d) + 1284 by omega, Nat.pow_add,← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  have eq := Nat.pow_le_pow_left (show 2897925 ≤ 8380417 by decide) (252-6*d)
  apply Nat.le_trans (Nat.mul_le_mul_left _ eq)
  rw [← Nat.pow_add, Nat.add_sub_of_le (show 6*d ≤ 252 by omega)]
  exact Nat.le_refl _

/-- Exact constants for the external zero bound and the union over
    ordered pairs. D < 2^226 suffices here. -/
theorem arithmetic : 14^256 < 8380417^43 ∧
    (2^226)^2 * cap * 2^1515 < 8380417^1536 := by
  unfold cap
  decide +kernel

private theorem restrict {X : Type} (xs : List X) (q : Prop) (p : X → Prop) (k : Nat)
    (h : q → total xs (fun x => bit (p x)) ≤ k) :
    total xs (fun x => @bit (q ∧ p x) (Classical.propDecidable _)) ≤ k := by
  by_cases e : q
  · apply Nat.le_trans _ (h e)
    apply monotone
    intro x
    by_cases v : p x <;> simp [bit,e,v]
  · simp [bit,e,constant]

theorem columnException (rank : FewZeros) :
    total Density.targets.xs (fun b => bit (exceptional b)) * 2^1515 < 8380417^1536 := by
  have bd : D ≤ 2^226 := Nat.le_of_lt Ideal.parameters.2.2.2
  have ub : D*D ≤ (2^226)^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul bd bd
  have cost : (product Density.wordSpace Density.wordSpace).xs.length * cap * 2^1515 <
      8380417^1536 := by
    rw [(product Density.wordSpace Density.wordSpace).size]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right cap ub)) arithmetic.2
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2^1515)
    (union Density.targets.xs (product Density.wordSpace Density.wordSpace).xs
      conflict cap (fun p =>
        restrict Density.targets.xs (p.1 ≠ p.2) (fun b => close b p.1 p.2) cap
          (fun ne => Nat.le_trans (columnCount _ _) (scaleBound _ (rank _ _ ne)))))) cost

def fits (a : Matrix) (b : Relation) (i : Input) (y : Output) (z : Vector) : Prop :=
  ∃ o : Direct.Offer, Direct.Admissible a b o ∧ o.1.input = i ∧ o.2 = y ∧ o.1.z = z

theorem uniqueReply (a : Matrix) (b : Relation) (good : ¬ exceptional b)
    (i : Input) (z : Vector) (x y : Output)
    (hx : fits a b i x z) (hy : fits a b i y z) : x = y := by
  obtain ⟨o,ho,io,rfl,zo⟩ := hx
  obtain ⟨p,hp,ip,rfl,zp⟩ := hy
  apply Classical.byContradiction
  intro ne
  exact good ⟨(o.2,p.2),(product Density.wordSpace Density.wordSpace).all _,
    ne,shared a b o p ho hp (io.trans ip.symm) (zo.trans zp.symm)⟩

private theorem atMostOne {X : Type} {n : Nat} (xs : Space X n) (p : X → Prop)
    (uniq : ∀ x y, p x → p y → x = y) :
    total xs.xs (fun x => bit (p x)) ≤ 1 := by
  by_cases h : ∃ x, p x
  · obtain ⟨x,hx⟩ := h
    have eq (y : X) : p y ↔ x = y := ⟨uniq x y hx, fun e => e ▸ hx⟩
    have j := single xs x (fun _ => 1)
    simp only [Nat.mul_one] at j
    apply Nat.le_of_eq
    apply Eq.trans _ j
    apply eqSum
    intro y
    simp [bit,eq y]
  · have no (x : X) : ¬ p x := fun e => h ⟨x,e⟩
    simp [bit,no,constant]

/-- The list may depend on the public instance and the input.
    The short offset and the choice among entries may depend on the reply. -/
theorem listCount (a : Matrix) (b : Relation) (good : ¬ exceptional b)
    (i : Input) (zs : List Vector) :
    total outputs.xs (fun y => bit (existsIn zs (fits a b i) y)) ≤ zs.length := by
  have h := union outputs.xs zs (fits a b i) 1
    (fun z => atMostOne outputs (fun y => fits a b i y z) (uniqueReply a b good i z))
  rw [Nat.mul_one] at h
  exact h

/-- After a union bound over fresh queries the displayed total list
    sizes, including the exceptional-column allowance. -/
theorem listBudget :
    (2^64 * 2^1515 + D) * 2^161 < D * 2^1515 ∧
    (2^128 * 2^1515 + D) * 2^97 < D * 2^1515 ∧
    (2^223 * 2^1515 + D) * 4 < D * 2^1515 := by
  have low := Ideal.parameters.2.2.1
  have high := Ideal.parameters.2.2.2
  unfold R at low
  omega

#print axioms arithmetic
#print axioms columnException
#print axioms uniqueReply
#print axioms listCount
#print axioms listBudget

end
end LatticePost.ListBound
