import PointMass
import Space

/-!
Auxiliary bounds in §§1, 7 and 8. These apply to ideal mathematical inputs.
In particular, the witness count is for the uniform replacement game only.
-/
namespace LatticePost.Bounds
open PointMass

set_option exponentiation.threshold 30000

/-- The two short vectors have 11 × 256 coefficients with nine possibilities
    each. A full relation value has 6 × 256 coefficients modulo 8380417. -/
abbrev Witness := Tuple 2816 9
abbrev Relation := Tuple 1536 8380417

noncomputable def hasWitness (image : Witness → Relation) (t : Relation) : Nat := by
  classical
  exact bit (∃ x, image x = t)

/-- For any fixed matrix (indeed for any function), the number of relation
    values admitting a short pair is at most the number of short pairs. -/
theorem witnessCount (image : Witness → Relation) :
    total (tuples 1536 8380417).xs (hasWitness image) ≤ 9^2816 := by
  classical
  let pick (t : Relation) : Witness :=
    if h : ∃ x, image x = t then Classical.choose h else fun _ => 0
  have witness (t : Relation) (ht : hasWitness image t ≠ 0) : image (pick t) = t := by
    unfold pick
    split
    · rename_i h
      exact Classical.choose_spec h
    · rename_i h
      simp [hasWitness, bit, h] at ht
  apply projection _ (tuples 1536 8380417).once _ _ (tuples 2816 9) pick
  · intro a c ha hc eq
    exact (witness a ha).symm.trans ((congrArg image eq).trans (witness c hc))
  · intro t
    unfold hasWitness bit
    split <;> omega

theorem uniformWitness (image : Witness → Relation) :
    total (tuples 1536 8380417).xs (hasWitness image) * 2^26399 <
      (tuples 1536 8380417).xs.length := by
  rw [(tuples 1536 8380417).size]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (witnessCount image))
  decide +kernel

/-- One coefficient of a negacyclic product by a sparse signed challenge.
    Each term is a secret coefficient with a possible sign change from
    the challenge and a second sign change when the exponent wraps. -/
def term (x : Fin 256 → Int) (i : Fin 256) (e : Fin 256 × Bool) : Int :=
  let v := x ⟨(i.val + 256 - e.1.val) % 256, Nat.mod_lt _ (by decide)⟩
  let signed := if e.2 then -v else v
  if i.val < e.1.val then -signed else signed

def coeff (x : Fin 256 → Int) (i : Fin 256) (c : List (Fin 256 × Bool)) : Int :=
  (c.map (term x i)).sum

theorem coeffBound (x : Fin 256 → Int) (i : Fin 256) (c : List (Fin 256 × Bool))
    (B : Int) (hx : ∀ j, -B ≤ x j ∧ x j ≤ B) :
    -((c.length : Int) * B) ≤ coeff x i c ∧ coeff x i c ≤ (c.length : Int) * B := by
  induction c with
  | nil => simp [coeff]
  | cons e c ih =>
    have h : -B ≤ term x i e ∧ term x i e ≤ B := by
      have := hx ⟨(i.val + 256 - e.1.val) % 256, Nat.mod_lt _ (by decide)⟩
      simp only [term]
      split <;> split <;> omega
    simp only [coeff, List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul] at ih ⊢
    omega

theorem shift196 (x : Fin 256 → Int) (i : Fin 256) (c : List (Fin 256 × Bool))
    (weight49 : c.length = 49) (hx : ∀ j, -4 ≤ x j ∧ x j ≤ 4) :
    -196 ≤ coeff x i c ∧ coeff x i c ≤ 196 := by
  have h := coeffBound x i c 4 hx
  rw [weight49] at h
  exact h

/-- The bound includes every hint bit accepted by verification. No honest
    rejection-sampling guard is assumed about the candidate signature. -/
def errorCoeff (v : Int) (hint : Bool) (t0 : Fin 256 → Int)
    (i : Fin 256) (c : List (Fin 256 × Bool)) : Int :=
  center (523776 * useHint hint v - v) + coeff t0 i c

theorem shortError (v : Int) (hint : Bool) (t0 : Fin 256 → Int)
    (i : Fin 256) (c : List (Fin 256 × Bool)) (weight49 : c.length = 49)
    (ht : ∀ j, -4096 ≤ t0 j ∧ t0 j ≤ 4096) :
    -724481 ≤ errorCoeff v hint t0 i c ∧ errorCoeff v hint t0 i c ≤ 724481 := by
  have hd := hintDistance v hint
  have hc := coeffBound t0 i c 4096 ht
  rw [weight49] at hc
  unfold errorCoeff
  omega

/-- Coefficient form of the verification identity with v = Az - 8192·c·t₁.
    The caller supplies the congruence relating v, the full t, and c·t₀. -/
theorem verificationIdentity (v az ct : Int) (hint : Bool) (t0 : Fin 256 → Int)
    (i : Fin 256) (c : List (Fin 256 × Bool))
    (h : (az - ct + coeff t0 i c) % 8380417 = v % 8380417) :
    (errorCoeff v hint t0 i c + az - ct) % 8380417 =
    (523776 * useHint hint v) % 8380417 := by
  unfold errorCoeff center
  omega

theorem differenceBound (x y : Int) (hx : -724481 ≤ x ∧ x ≤ 724481)
    (hy : -724481 ≤ y ∧ y ≤ 724481) :
    -1448962 ≤ x-y ∧ x-y ≤ 1448962 := by omega

#print axioms witnessCount
#print axioms uniformWitness
#print axioms shift196
#print axioms shortError
#print axioms verificationIdentity
#print axioms differenceBound
end LatticePost.Bounds
