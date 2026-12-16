import Theorem1
import Bounds

/-!
Section 7. Identify the finite spaces in the counting argument with the
short keys and full relations used by the signing and simulation games.
-/
namespace LatticePost.Recovery
open ClassicalGame PointMass Transform Bounds
noncomputable section
set_option exponentiation.threshold 30000

abbrev Candidate := Column → Signed

private def signedDigit (v : Fin 9) : Int := (v.val : Int) - 4
private def digit (v : Int) (h : -4 ≤ v ∧ v ≤ 4) : Fin 9 :=
  ⟨(v+4).toNat,by omega⟩

private theorem bounds (v : Fin 9) : -4 ≤ signedDigit v ∧ signedDigit v ≤ 4 := by
  unfold signedDigit
  omega

private def first (c : Column) (i : Index) : Fin 2816 :=
  ⟨256*c.val + i.val,by omega⟩
private def second (r : Row) (i : Index) : Fin 2816 :=
  ⟨1280 + 256*r.val + i.val,by omega⟩

/-- Uniform tuples of 2816 base-nine digits give five short signing
    polynomials and six short error polynomials. -/
def secrets (x : Witness) : Secrets where
  s1 c i := signedDigit (x (first c i))
  s2 r i := signedDigit (x (second r i))
  first _ _ := bounds _
  second _ _ := bounds _

def code (sk : Secrets) : Witness := fun j =>
  if h : j.val < 1280 then
    let c : Column := ⟨j.val / 256,by omega⟩
    let i : Index := ⟨j.val % 256,by omega⟩
    digit (sk.s1 c i) (sk.first c i)
  else
    let r : Row := ⟨(j.val-1280) / 256,by omega⟩
    let i : Index := ⟨(j.val-1280) % 256,by omega⟩
    digit (sk.s2 r i) (sk.second r i)

theorem codeSecrets (x : Witness) : code (secrets x) = x := by
  funext j
  unfold code
  split
  · have e : first ⟨j.val/256,by omega⟩ ⟨j.val%256,by omega⟩ = j :=
      Fin.ext (Nat.div_add_mod _ _)
    apply Fin.ext
    simp only [secrets,digit,signedDigit,e]
    omega
  · have e : second ⟨(j.val-1280)/256,by omega⟩ ⟨(j.val-1280)%256,by omega⟩ = j := by
      apply Fin.ext
      simp only [second]
      omega
    apply Fin.ext
    simp only [secrets,digit,signedDigit,e]
    omega

theorem secretsCode (sk : Secrets) : secrets (code sk) = sk := by
  have a : (secrets (code sk)).s1 = sk.s1 := by
    funext c i
    have lt : (first c i).val < 1280 := by simp only [first]; omega
    have ec : (⟨(first c i).val/256,by omega⟩ : Column) = c :=
      Fin.ext (by simp only [first]; omega)
    have ei : (⟨(first c i).val%256,by omega⟩ : Index) = i :=
      Fin.ext (by simp only [first]; omega)
    have := sk.first c i
    simp only [secrets,code,dif_pos lt,signedDigit,digit,ec,ei]
    omega
  have b : (secrets (code sk)).s2 = sk.s2 := by
    funext r i
    have ge : ¬(second r i).val < 1280 := by simp only [second]; omega
    have er : (⟨((second r i).val-1280)/256,by omega⟩ : Row) = r :=
      Fin.ext (by simp only [second]; omega)
    have ei : (⟨((second r i).val-1280)%256,by omega⟩ : Index) = i :=
      Fin.ext (by simp only [second]; omega)
    have := sk.second r i
    simp only [secrets,code,dif_neg ge,signedDigit,digit,er,ei]
    omega
  have ext {x y : Secrets} (h : x.s1 = y.s1) (g : x.s2 = y.s2) : x = y := by
    cases x; cases y; cases h; cases g; rfl
  exact ext a b

/-- The full relation is canonical in [0,q), in row / coefficient order. -/
def full (t : Relation) : Full := fun r i => (t (output r i)).val

def flattenRelation (t : Full) : Relation := fun j =>
  residue (t ⟨j.val/256,by omega⟩ ⟨j.val%256,by omega⟩)

def sampleRelation (a : Matrix) (x : Witness) : Relation :=
  flattenRelation (relation a (secrets x))

theorem fullFlat (t : Full) (r : Row) (i : Index) :
    full (flattenRelation t) r i = t r i % 8380417 := by
  have er : (⟨(output r i).val/256,by omega⟩ : Row) = r :=
    Fin.ext (by simp only [output]; omega)
  have ei : (⟨(output r i).val%256,by omega⟩ : Index) = i :=
    Fin.ext (by simp only [output]; omega)
  simp only [full,flattenRelation,er,ei,residue]
  omega

theorem flatFull (t : Relation) : flattenRelation (full t) = t := by
  funext j
  have e : output ⟨j.val/256,by omega⟩ ⟨j.val%256,by omega⟩ = j := Fin.ext (Nat.div_add_mod _ _)
  apply Fin.ext
  simp only [flattenRelation,full,e,residue]
  omega

theorem fullSample (a : Matrix) (x : Witness) :
    full (sampleRelation a x) = relation a (secrets x) := by
  funext r i
  rw [sampleRelation,fullFlat]
  simp only [relation,Int.emod_emod]

/-- The public acceptance test, including the centered error bound. -/
def noise (a : Matrix) (t : Relation) (v : Candidate) : Full :=
  fun r i => center (full t r i - mat a (pack v) r i)

def Valid (a : Matrix) (t : Relation) (v : Candidate) : Prop :=
  (∀ c, Small (v c)) ∧ ∀ r, Small (noise a t v r)

/-- Decide the two finite families of inequalities directly. The image
    predicate used in the counting proof is never part of the test. -/
instance (a : Matrix) (t : Relation) (v : Candidate) : Decidable (Valid a t v) := by
  unfold Valid Small
  infer_instance

def accepts (a : Matrix) (t : Relation) : Option Candidate → Bool
  | none => false
  | some v => decide (Valid a t v)

theorem valid_iff (a : Matrix) (t : Relation) (v : Candidate) :
    Valid a t v ↔ ∃ x : Witness, (secrets x).s1 = v ∧ sampleRelation a x = t := by
  constructor
  · intro h
    let sk : Secrets := ⟨v,noise a t v,h.1,h.2⟩
    refine ⟨code sk,by rw [secretsCode],?_⟩
    suffices e : full (sampleRelation a (code sk)) = full t by
      simpa only [flatFull] using congrArg flattenRelation e
    rw [fullSample,secretsCode]
    funext r i
    have small : 0 ≤ full t r i ∧ full t r i < 8380417 := by unfold full; omega
    change (mat a (pack v) r i + center (full t r i - mat a (pack v) r i)) % 8380417 =
      full t r i
    unfold center
    omega
  · rintro ⟨x,rfl,rfl⟩
    refine ⟨(secrets x).first,?_⟩
    intro r i
    have := (secrets x).second r i
    unfold noise
    rw [fullSample]
    unfold relation center
    omega

theorem exactAccepted (a : Matrix) (x : Witness) :
    accepts a (sampleRelation a x) (some (secrets x).s1) = true := by
  rw [accepts,decide_eq_true_eq,valid_iff]
  exact ⟨x,rfl,rfl⟩

theorem absent (a : Matrix) (t : Relation) (h : hasWitness (sampleRelation a) t = 0)
    (v : Option Candidate) : accepts a t v = false := by
  cases v with
  | none => rfl
  | some s =>
    rw [accepts,decide_eq_false_iff_not,valid_iff]
    rintro ⟨x,_,hx⟩
    have e : ∃ y, sampleRelation a y = t := ⟨x,hx⟩
    simp [hasWitness,bit,e] at h

#print axioms codeSecrets
#print axioms secretsCode
#print axioms valid_iff
#print axioms exactAccepted
#print axioms absent

end
end LatticePost.Recovery
