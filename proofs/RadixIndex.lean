import RadixLoops

/-! The public decoder checks the magnitude before unsigned subtraction.
    The computed carry is already a canonical digit on either branch. -/
namespace LatticePost.Reference.Radix
open Wire (indexOf radix radixPos ProfileId)
open Wide (halfRadix)

def carry (h w : Nat) (z : Int) : Nat :=
  let d := (z.natAbs-1)/w
  if z > 0 then h+d else h-1-d

def interval (digit h w : Nat) (z : Int) : Prop :=
  let u := (digit : Int)-h
  let low := u*w + if u ≥ 0 then 1 else 0
  low ≤ z ∧ z < low+w

variable {w h : Nat} {z : Int}

theorem carryLaw (hw : 0 < w) (ok : z ≠ 0 ∧ z.natAbs ≤ w*h) :
    (z.natAbs-1)/w < h ∧ carry h w z < 2*h ∧
    interval (carry h w z) h w z := by
  let d := (z.natAbs-1)/w
  have hd : d < h := by
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    rw [Nat.mul_comm]
    omega
  have he : ((z.natAbs : Int)-1)/(w : Int) = (d : Int) := by
    unfold d
    rw [Int.natCast_ediv,Int.ofNat_sub (by omega)]
    rfl
  obtain ⟨lower,upper⟩ := (Int.ediv_eq_iff_of_pos (by omega : (0 : Int) < w)).mp he
  have nonneg : 0 ≤ (d : Int) := Int.natCast_nonneg _
  refine ⟨hd,?_⟩
  change (if z > 0 then h+d else h-1-d) < 2*h ∧ _
  by_cases pos : z > 0
  · have digit : carry h w z = h+d := if_pos pos
    rw [digit,if_pos pos]
    refine ⟨by omega,?_⟩
    dsimp only [interval]
    rw [show ((↑(h+d) : Int)-h) = d by omega,if_pos (by omega)]
    omega
  · have digit : carry h w z = h-1-d := if_neg pos
    rw [digit,if_neg pos]
    refine ⟨by omega,?_⟩
    dsimp only [interval]
    rw [show ((↑(h-1-d) : Int)-h) = -(d : Int)-1 by omega,if_neg (by omega),
      Int.sub_mul,Int.neg_mul,Int.one_mul]
    omega

theorem carryIndex (hw : 0 < w) (ok : z ≠ 0 ∧ z.natAbs ≤ w*h) :
    carry h w z = (indexOf h w z).toNat % (2*h) := by
  obtain ⟨_,lt,bounds⟩ := carryLaw hw ok
  have e := (Wire.locate _ _ _ _ (by omega : (0 : Int) < w) bounds).2
  rw [e,Int.toNat_natCast,Nat.mod_eq_of_lt lt]

theorem intervalIff (hw : 0 < w) (hp : 0 < 2*h) :
    interval ((indexOf h w z).toNat % (2*h)) h w z ↔
      z ≠ 0 ∧ z.natAbs ≤ w*h := by
  constructor
  · intro ok
    have pos : (0 : Int) < w := by omega
    have nz := (Wire.locate _ _ _ _ pos ok).1
    have small := Nat.mod_lt (indexOf h w z).toNat hp
    have hi : (↑((indexOf h w z).toNat % (2*h)) : Int) < 2*h := by omega
    have bound := Codec44.digitBound _ _ _ _ pos (by omega) hi ok
    rw [← Int.natCast_mul] at bound
    omega
  · intro ok
    rw [← carryIndex hw ok]
    exact (carryLaw hw ok).2.2

/-- The global check is equivalent to the short-circuit decoder on its
    public result. No value is returned if any coefficient is invalid. -/
def run {n : Nat} (b : Nat) (i : ProfileId) (w : Nat) (z : Fin n → Int) :
    Option (Seeded.Bytes b) :=
  if ∀ j, z j ≠ 0 ∧ (z j).natAbs ≤ w*halfRadix i then
    decode b (fun j : Fin n => ⟨carry (halfRadix i) w (z j) % radix i,
      Nat.mod_lt _ (radixPos i)⟩)
  else none

theorem runLaw {n : Nat} (b : Nat) (i : ProfileId) (hw : 0 < w) (z : Fin n → Int) :
    run b i w z =
      if ∀ j, z j ≠ 0 ∧ (z j).natAbs ≤ w*halfRadix i then
        decode b (fun j : Fin n => ⟨(indexOf (halfRadix i) w (z j)).toNat % radix i,
          Nat.mod_lt _ (radixPos i)⟩)
      else none := by
  unfold run
  split
  · rename_i ok
    congr 1
    funext j
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (carryLaw hw (ok j)).2.1).trans (carryIndex hw (ok j))
  · rfl

theorem run44 (i : ProfileId) (z : Codec44.Response) :
    run (Codec44.capacity i) i (Codec44.width i) z = Codec44.decodeResponse i z := by
  rw [runLaw _ _ (Codec44.intervals i).1]
  exact decode44 i z

theorem run65 (i : ProfileId) (z : Wire.Response) :
    (run (Wire.capacity i) i (Wide.width i) z).map (fun x => (⟨i,x⟩ : Wire.Payload)) =
    Wire.recoverZ i z := by
  rw [runLaw _ _ (Wide.sizes i).1,← decode65]
  have same : Wire.inside (Wire.candidateFrame i z) z ↔
      ∀ j, z j ≠ 0 ∧ (z j).natAbs ≤ Wide.width i * halfRadix i := by
    apply forall_congr'
    intro j
    exact intervalIff (z := z j) (h := halfRadix i) (Wide.sizes i).1 (radixPos i)
  split
  · rename_i good
    split
    · rfl
    · rename_i no
      exact False.elim (no (same.mpr good))
  · rename_i bad
    split
    · rename_i yes
      exact False.elim (bad (same.mp yes))
    · rfl

#print axioms carryLaw
#print axioms carryIndex
#print axioms intervalIff
#print axioms run44
#print axioms run65
end LatticePost.Reference.Radix
