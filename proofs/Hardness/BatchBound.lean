import Hardness.PaidBlocks

/-!
Algebra for the single parallel batch theorem. The sampling, coupling
and deferral arguments giving the inputs to 'combine' remain external hypotheses.
-/
namespace LatticePost.Batch
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded Stream Wire
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m : Nat} [Field R] [LinearOrder R] [OrderedRing R]

def commitment (a : Matrix) (pub : Ordinary.Public) (e : Expand) (s : Signature) :=
  (Ordinary.checkPoint a pub e (fun _ => 0) s).2

theorem target (a : Matrix) (rho : Seed) (pub : Ordinary.Public)
    (f : Source) (past : Issued Payload) (tag : Byte) (xs : List Byte)
    (ok : packetWin a rho pub f past tag xs) :
    ∃ p s, submission tag xs = some (p,s) ∧ p ∉ atCommitment past (QuantumForgery.commitment a pub (rawExpand f) s) ∧
      s.1 = rawH f (rawDigest f (publicBytes rho pub) p,commitment a pub (rawExpand f) s) := by
  obtain ⟨p,s,dec,w⟩ := (packetIff _ _ _ _ _ _ _).mp ok
  exact ⟨p,s,dec,w.1,w.2.2.2.2⟩

theorem signRow (a : Matrix) (f : Source) (pk : List Byte) (p : Payload) (z : Wide.Bundle) :
    (Wide.point a (attemptInput f pk p) z).1 = rawDigest f pk p := rfl

theorem roleSeparation (tr : Digest) (p : Payload) (x : Input) :
    render (.message tr p) ≠ render (.challenge x) := by
  intro h
  cases Wire.disjoint h

theorem uniqueInput (tr : Digest) (p q : Payload)
    (h : render (.message tr p) = render (.message tr q)) : p = q := by
  cases Wire.disjoint h
  rfl

-- A branch may choose both its claimed seed and commitment using any
-- information unchanged by overwriting the single entry it claims.
theorem entryGuess (x : Input) (y : Seeds) (wt : Oracle → R)
    (stable : ∀ h val, wt (overrideEntry h x val) = wt h) :
    (avg tables.xs fun h => if y = h x then wt h else 0) =
      (Nat.cast (2^384 : Nat) : R)⁻¹ * avg tables.xs wt := by
  let test := fun t : Pair Input Seeds => if y = t.1 x then wt t.1 else 0
  have e := rearrange tables seeds test (swapEntry x) (swapEntry x) (swapTwice x) (swapTwice x)
  have each (h : Oracle) (v : Seeds) : test (swapEntry x (h,v)) = if y = v then wt h else 0 := by
    have k : overrideEntry h x v x = v := by simp [overrideEntry,ClassicalStep.put]
    simp only [test,swapEntry,k,stable]
  have eq (h : Oracle) : (avg seeds.xs fun v => test (swapEntry x (h,v))) =
      (Nat.cast (2^384 : Nat) : R)⁻¹ * wt h := by
    simp only [avg,each,oneAddress]
    rw [seeds.size]
    rfl
  rw [← avgMul]
  simp only [eq] at e
  rw [e]
  exact (by simp only [test,avgConst _ seedCount])

theorem independentOutput (outputs : List X) (d : Digest) (c : X → Digits)
    (y : X → Seeds) (wt : Oracle → X → R)
    (stable : ∀ h j val, wt (overrideEntry h (d,c j) val) j = wt h j) :
    (avg tables.xs fun h => sum outputs fun j =>
       if y j = h (d,c j) then wt h j else 0) =
      (Nat.cast (2^384 : Nat) : R)⁻¹ * avg tables.xs (fun h => sum outputs (wt h)) := by
  rw [avgSum,avgSum,← scalar]
  apply congrArg (sum outputs)
  funext j
  exact entryGuess _ _ _ (fun h val => stable h j val)

private theorem listed (xs : Space X m) (keys : List X) (a : R) (ha : 0 ≤ a) :
    sum xs.xs (fun x => if x ∈ keys then a else 0) ≤ Nat.cast keys.length * a := by
  induction keys with
  | nil =>
    simp only [List.not_mem_nil,if_false,sumZero,List.length_nil,Semiring.natCast_zero,
      Semiring.zero_mul]
    exact Preorder.le_refl _
  | cons y keys ih =>
    have h : sum xs.xs (fun x => if x ∈ y::keys then a else 0) ≤
        sum xs.xs (fun x => (if y = x then a else 0) + (if x ∈ keys then a else 0)) := by
      apply sumLe
      intro x
      simp only [List.mem_cons]
      by_cases hy : y = x
      · subst x; by_cases ht : y ∈ keys <;> simp [ht] <;> grind
      · by_cases ht : x ∈ keys <;> simp [ht,hy,Ne.symm hy] <;> grind
    rw [sumAdd,oneAddress,List.length_cons,Semiring.natCast_succ] at *
    grind

-- One basis address list may contain repeated queries and superpose roles.
theorem listMass (xs : Space X m) (b : Space I n) (keys : I → List X) (u : I → R)
    (r : Nat) (cap : ∀ i, (keys i).length ≤ r) :
    sum xs.xs (fun x => energy (coords b) (project (fun i => x ∈ keys i) u)) ≤
      Nat.cast r * energy (coords b) u := by
  simp only [energy,coords]
  rw [Hidden.exchange,← scalar]
  apply sumLe
  intro i
  have nn : 0 ≤ u i * u i := by have : 0 ≤ (u i)^2 := OrderedRing.sq_nonneg; grind
  refine Preorder.le_trans ?_ (OrderedRing.mul_le_mul_of_nonneg_right (natLe (cap i)) nn)
  refine Preorder.le_trans ?_ (listed xs (keys i) (u i * u i) nn)
  apply sumLe
  intro x
  unfold project
  split <;> grind

-- Two batch response permutations agree off a union of bad address blocks.
theorem change (b : Space I n) (addr : I → X) (p q : Call addr)
    (bad : X → Prop) (agree : ∀ i, ¬bad (addr i) → p.perm i = q.perm i)
    (v : I → R) :
    sep b (v ∘ p.perm) (v ∘ q.perm) ≤
      4 * energy (coords b) (project (fun i => bad (addr i)) v) := by
  let z := project (fun i => bad (addr i)) v
  have eq : sep b (v ∘ p.perm) (v ∘ q.perm) = sep b (z ∘ p.perm) (z ∘ q.perm) := by
    unfold sep
    apply congrArg (energy (coords b))
    funext i
    by_cases h : bad (addr i)
    · simp only [Function.comp_apply,z,project,Call.fixed,if_pos h]
    · simp only [Function.comp_apply,agree i h,AddCommGroup.sub_self]
  rw [eq]
  have s := localDistance b ((oracle (R := R) b p).act z) ((oracle b q).act z)
    (by rw [Gate.preserve,Gate.preserve])
  rw [Gate.preserve] at s
  exact s

omit [LinearOrder R] [OrderedRing R] in
theorem splitAmplitude (addr : I → X) (p q : Call addr) (used : X → Prop)
    (agree : ∀ i, ¬used (addr i) → p.perm i = q.perm i)
    (u : I → R) :
    let z := project (fun i => used (addr i)) u
    ∀ i, u (q.perm i) = u (p.perm i) + z (q.perm i) - z (p.perm i) := by
  intro z i
  by_cases h : used (addr i)
  · simp only [z,project,Call.fixed,if_pos h]; grind
  · rw [agree i h]; grind

variable (b : Space I n)

theorem three (v a c d : I → R) (h : ∀ i, v i = a i + c i - d i) :
    energy (coords b) v ≤
      3 * (energy (coords b) a + energy (coords b) c + energy (coords b) d) := by
  simp only [energy,coords,← sumAdd,← scalar]
  apply sumLe
  intro i
  rw [h i]
  have h1 : 0 ≤ (a i - c i)^2 := OrderedRing.sq_nonneg
  have h2 : 0 ≤ (a i + d i)^2 := OrderedRing.sq_nonneg
  have h3 : 0 ≤ (c i + d i)^2 := OrderedRing.sq_nonneg
  grind

theorem compare (v z : I → R) :
    4 * energy (coords b) v ≤ 5 * energy (coords b) z + 20 * sep b v z := by
  simp only [sep,energy,coords,← scalar,← sumAdd]
  apply sumLe
  intro i
  have : 0 ≤ (4*v i - 5*z i)^2 := OrderedRing.sq_nonneg
  grind

-- One vector includes all classical transcripts and random settings, weighted
-- by their square-root probabilities. The three terms are base, changed on
-- a queried frame, and original on that same projection.
theorem combine (v a c d a' c' d' : I → R) (h : ∀ i, v i = a i + c i - d i)
    (s cap delta : R) (pos : 0 ≤ s)
    (clean : s * (energy (coords b) a' + energy (coords b) c' + energy (coords b) d') ≤ cap)
    (cost : s * (sep b a a' + sep b c c' + sep b d d') ≤ delta) :
    4 * (s * energy (coords b) v) ≤ 15 * cap + 60 * delta := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left (three b v a c d h) pos
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left (compare b a a') pos
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left (compare b c c') pos
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left (compare b d d') pos
  grind

def cleanUnits (r t : Nat) := (1+2*r)*(2^128+t)
def errorUnits (r : Nat) := (1+2*r)*(4*r)
def numerator (r t : Nat) := 15*cleanUnits r t + 60*errorUnits r

theorem endpoint {w r t : Nat} (budget : FullColumn.original w r t ≤ 2^128) :
    numerator r t * 2^275 < 4*2^512 := by
  obtain ⟨hr,ht,_⟩ := FullColumn.room w budget
  have h : numerator r t ≤ numerator (2^106) (2^102) := by
    unfold numerator cleanUnits errorUnits
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h) (by decide +kernel)

theorem allCaps {w r t : Nat} (budget : FullColumn.original w r t ≤ 2^128)
    (v a c d a' c' d' : I → R) (h : ∀ i, v i = a i + c i - d i)
    (clean : Nat.cast (2^512 : Nat) *
      (energy (coords b) a' + energy (coords b) c' + energy (coords b) d') ≤
        Nat.cast (cleanUnits r t))
    (cost : Nat.cast (2^512 : Nat) * (sep b a a' + sep b c c' + sep b d d') ≤
        Nat.cast (errorUnits r)) :
    Nat.cast (2^275 : Nat) * energy (coords b) v < 1 := by
  have estimate := combine b v a c d a' c' d' h _ _ _ (natPos _) clean cost
  have small := natLe (R := R) (endpoint budget)
  unfold numerator at small
  rw [Semiring.natCast_succ,Semiring.natCast_mul,Semiring.natCast_add,Semiring.natCast_mul,
      Semiring.natCast_mul,Semiring.natCast_mul,← Semiring.ofNat_eq_natCast 4,
      ← Semiring.ofNat_eq_natCast 15,← Semiring.ofNat_eq_natCast 60] at small
  have numeric (p u v s t : R) (hu : 0 ≤ s) (hv : 0 ≤ t)
      (h1 : 4 * (s * p) ≤ 15*u + 60*v)
      (h2 : (15*u + 60*v)*t + 1 ≤ 4*s) : t*p < 1 := by
    have now := OrderedRing.mul_le_mul_of_nonneg_left h1 hv
    have one : (0:R) < 1 := OrderedRing.zero_lt_one
    apply Classical.byContradiction
    intro no
    have large : (1:R) ≤ t*p := by grind
    have back := OrderedRing.mul_le_mul_of_nonneg_left large hu
    grind
  exact numeric _ _ _ _ _ (natPos _) (natPos _) estimate small

#print axioms target
#print axioms signRow
#print axioms roleSeparation
#print axioms uniqueInput
#print axioms entryGuess
#print axioms independentOutput
#print axioms listMass
#print axioms change
#print axioms splitAmplitude
#print axioms three
#print axioms compare
#print axioms combine
#print axioms endpoint
#print axioms allCaps
end
end LatticePost.Batch
