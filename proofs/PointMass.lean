import LatticePost
import Counts

/-!
Section 4 of docs/security-proof.md. The main statement, pointMass, is
conditional on the two fields of ProjectionBounds. The source denominator
uses the smallest of the three mask widths. No floating point arithmetic is used.
-/
namespace LatticePost
namespace PointMass

def center (x : Int) := (x + 4190208) % 8380417 - 4190208

/-- A common high digit implies proximity even across the cell at zero. -/
theorem digitDistance (x y : Int) (h : high x = high y) :
    -523776 ≤ center (x-y) ∧ center (x-y) ≤ 523776 := by
  unfold high at h
  let a := (x % 8380417 + 261887) / 523776
  let b := (y % 8380417 + 261887) / 523776
  have cases16 : a = b ∨ a = b+16 ∨ b = a+16 := by unfold a b; omega
  unfold a b at cases16
  unfold center
  rcases cases16 with hh|hh|hh <;> omega

/-- §7 also needs an error bound for an arbitrary Boolean hint. -/
theorem hintDistance (x : Int) (b : Bool) :
    -523777 ≤ center (523776 * useHint b x - x) ∧
      center (523776 * useHint b x - x) ≤ 523777 := by
  have hh : high x = (x % 8380417 + 261887) / 523776 ∨
      high x = (x % 8380417 + 261887) / 523776 - 16 := by
    unfold high; omega
  have h0 : 0 ≤ high x ∧ high x ≤ 15 := by unfold high; omega
  have up : (high x + 1) % 16 = high x + 1 ∨ (high x + 1) % 16 = 0 := by omega
  have dn : (high x - 1) % 16 = high x - 1 ∨ (high x - 1) % 16 = 15 := by omega
  unfold center useHint
  split
  · split
    · rename_i pos
      simp only [lowPart] at pos
      split at pos <;> rcases hh with hh|hh <;> rcases up with hu|hu <;> omega
    · rename_i neg
      simp only [lowPart] at neg
      split at neg <;> rcases hh with hh|hh <;> rcases dn with hd|hd <;> omega
  · rcases hh with hh|hh <;> omega

/-- An abstract unrounded matrix image of an offset, before the message translation.
    A fixed matrix and profile share this function across all messages. -/
abbrev Image := Fin 1536 → Int
variable {X : Type}

/-- Number of draws having the selected high digits after an arbitrary translation. -/
noncomputable def mass (xs : List X) (image : X → Image) (shift target : Image) : Nat := by
  classical
  exact total xs (fun x => bit (∀ k, high (image x k + shift k) = target k))

noncomputable def closePair (image : X → Image) (p : X × X) : Nat := by
  classical
  exact bit (∀ k, -523776 ≤ center (image p.1 k - image p.2 k) ∧
    center (image p.1 k - image p.2 k) ≤ 523776)

/-- One bound works simultaneously for every translated box and target.
    The right side can be averaged over matrices without summing over messages. -/
theorem translated (xs : List X) (image : X → Image) (shift target : Image) :
    mass xs image shift target ^ 2 ≤ total (pairs xs) (closePair image) := by
  classical
  unfold mass
  rw [squaredHits]
  apply monotone
  intro p
  simp only [closePair, bit]
  split <;> rename_i h
  · split <;> rename_i g
    · have near : ∀ k, -523776 ≤ center (image p.1 k - image p.2 k) ∧
          center (image p.1 k - image p.2 k) ≤ 523776 := by
        intro k
        have hd := digitDistance _ _ ((h k).trans (g k).symm)
        have cancel : image p.1 k + shift k - (image p.2 k + shift k) =
            image p.1 k - image p.2 k := by omega
        rw [cancel] at hd
        exact hd
      simp [near]
    · simp
  · simp

/-- A shift of any profile has no duplicate residues within a coordinate. -/
theorem slotResidue (b : Profile) (i j : Slot (width b) 196) (d : Int)
    (eq : (i.val + d) % 8380417 = (j.val + d) % 8380417) : i = j := by
  have := i.property
  have := j.property
  apply Subtype.ext
  cases b <;> simp [width] at * <;> omega

/- Integer version of the estimate in §4. Each NTT position concerns
   five mask components and six matrix rows. -/
def s : Nat := 175089^5
def q : Nat := 8380417^6
def r : Nat := (4*261888+1)^6
def num : Nat := (q + r*s)^256
def den : Nat := (q*s)^256

set_option exponentiation.threshold 5000 in
theorem numeric : (2^2303 : Nat)^2 * (3*num) < den := by decide +kernel

set_option exponentiation.threshold 5000 in
/-- The *estimate* in §4 cannot by itself certify one more binary digit.
    This lower bound concerns the formula, not the true point mass. -/
theorem numericLimit : den ≤ (2^2304 : Nat)^2 * (3*num) := by decide +kernel

theorem maskSize (b : Profile) : 175089 ≤ width b + 2*196 := by
  cases b <;> decide

variable {K Y : Type}
/-- One profile, with a fixed list of uniform offset draws, its unrounded
    linear images and the common-zero patterns of offset differences. -/
structure Box (K X : Type) where
  draws : List X
  positive : 0 < draws.length
  image : K → X → Image
  zeros : X × X → List Bool
  size : ∀ p, (zeros p).length = 256

/-- Ranks.lean derives these bounds from coordinate separation and uniform draws.
    The first counts pairs of draws. The second counts matrices for each pair. -/
structure ProjectionBounds (ks : List K) (b : Box K X) : Prop where
  source : ∀ z, total (pairs b.draws) (fun p => bit (b.zeros p = z)) *
    weight s 1 z ≤ (pairs b.draws).length
  rows : ∀ p, total ks (fun k => closePair (b.image k) p) * weight 1 q (b.zeros p) ≤
    ks.length * weight 1 r (b.zeros p)

noncomputable def proximity (b : Box K X) (k : K) :=
  total (pairs b.draws) (closePair (b.image k))

theorem closeTotal (ks : List K) (b : Box K X) (bounds : ProjectionBounds ks b) :
    total ks (proximity b) * den ≤ b.draws.length^2 * ks.length * num := by
  have h := averageClose (pairs b.draws) ks 256 s q r b.zeros
    (fun p k => closePair (b.image k) p) b.size bounds.source bounds.rows
  rw [pairLength] at h
  exact h

variable {Z : Type}

/-- Multiply each selected count by both unused sample counts. -/
noncomputable def chosen (a : Box K X) (b : Box K Y) (c : Box K Z)
    (pick : K → Profile) (shift target : K → Image) (k : K) : Nat :=
  match pick k with
  | .bytes160 => mass a.draws (a.image k) (shift k) (target k) * (b.draws.length*c.draws.length)
  | .bytes320 => mass b.draws (b.image k) (shift k) (target k) * (a.draws.length*c.draws.length)
  | .bytes413 => mass c.draws (c.image k) (shift k) (target k) * (a.draws.length*b.draws.length)

theorem selectedSquare (a : Box K X) (b : Box K Y) (c : Box K Z)
    (pick : K → Profile) (shift target : K → Image) (k : K) :
    chosen a b c pick shift target k ^ 2 ≤
       proximity a k * (b.draws.length*c.draws.length)^2 +
       proximity b k * (a.draws.length*c.draws.length)^2 +
       proximity c k * (a.draws.length*b.draws.length)^2 := by
  unfold chosen
  split <;> rw [Nat.mul_pow] <;>
    apply Nat.le_trans (Nat.mul_le_mul_right _ (translated _ _ _ _)) <;>
    unfold proximity <;> omega

set_option exponentiation.threshold 5000 in
/-- Strict §4 bound, with adaptive profile, translation and target. -/
theorem pointMass (ks : List K) (nonempty : 0 < ks.length)
    (a : Box K X) (b : Box K Y) (c : Box K Z)
    (ha : ProjectionBounds ks a) (hb : ProjectionBounds ks b) (hc : ProjectionBounds ks c)
    (pick : K → Profile) (shift target : K → Image) :
    total ks (chosen a b c pick shift target) * 2^2303 <
      ks.length * (a.draws.length * (b.draws.length*c.draws.length)) := by
  exact strictAverage (Nat.mul_pos nonempty (Nat.mul_pos a.positive (Nat.mul_pos b.positive c.positive)))
    (threeProfiles ks _ _ _ den num (proximity a) (proximity b) (proximity c) _
      (closeTotal ks a ha) (closeTotal ks b hb) (closeTotal ks c hc)
      (selectedSquare a b c pick shift target)) numeric

#print axioms digitDistance
#print axioms hintDistance
#print axioms translated
#print axioms slotResidue
#print axioms maskSize
#print axioms averageClose
#print axioms numeric
#print axioms numericLimit
#print axioms pointMass

end PointMass
end LatticePost
