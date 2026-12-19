import FinishArithmetic

/-! Acceptance and hint decisions for the final coefficient loops.
    The summary uses a conjunction over positions and the final weight.
    Polynomial products in this model have their mathematical values. -/
namespace LatticePost.Reference
open PointMass Classical
noncomputable section

def edges {n : Nat} (limit : Int) (w : Nat) (lo z : Vec n) :=
  ∀ i, response limit w (lo i) (z i)

theorem edgesEq {n w : Nat} {limit : Int} {lo z : Vec n}
    (lim : 0 < limit ∧ limit ≤ 524091) (width : 0 < w ∧ w ≤ 524091)
    (left : ∀ i, -524091 ≤ lo i ∧ lo i ≤ 524091)
    (raw : ∀ i, -8380417 ≤ z i ∧ z i < 8380417) :
    edges limit w lo z ↔ inBox w lo z ∧ (∀ i, -limit ≤ z i ∧ z i ≤ limit) := by
  unfold edges inBox
  have hw : 0 < (w : Int) ∧ (w : Int) ≤ 524091 := by omega
  simp only [responseEq lim hw (left _) (raw _),forall_and]

def canonical {n : Nat} (u : Vec n) : Vec n := fun i => u i % 8380417

def hints {n : Nat} (gamma count : Int) (r v : Vec n) :=
  fun i => hinted gamma count (r i) (v i)

def postcheck {n : Nat} (gamma beta count : Int) (max : Nat) (r v : Vec n) :=
  (∀ i, guardAt gamma beta count (r i) (v i)) ∧
    (digits n).xs.countP (hints gamma count r v) ≤ max

theorem post44 {r v : Sign44.Image} (ok : ∀ i, admissible (r i) (v i)) :
    hints 95232 44 r v = Sign44.hint (canonical r) v ∧
    (postcheck 95232 78 44 80 r v ↔ Sign44.passes (canonical r) v) := by
  have same : hints 95232 44 r v = Sign44.hint (canonical r) v := by
    funext i
    simp only [hints,hint44 (ok _),Sign44.hint,canonical,Sign44.high,
      Int.emod_add_emod,Int.emod_emod]
  refine ⟨same,?_⟩
  simp only [postcheck,same,guard44 (ok _),forall_and,Sign44.passes,Sign44.guardLow,
    canonical,Sign44.lowPart,Sign44.high,Int.emod_emod,and_assoc]

theorem post65 {r v : Vec 1536} (ok : ∀ i, admissible (r i) (v i)) :
    hints 261888 16 r v = ClassicalGame.hint (canonical r) v ∧
    (postcheck 261888 196 16 55 r v ↔ ClassicalGame.passes (canonical r) v) := by
  have same : hints 261888 16 r v = ClassicalGame.hint (canonical r) v := by
    funext i
    simp only [hints,hint65 (ok _),ClassicalGame.hint,canonical,high,
      Int.emod_add_emod,Int.emod_emod]
  refine ⟨same,?_⟩
  simp only [postcheck,same,guard65 (ok _),forall_and,ClassicalGame.passes,
    ClassicalGame.guardLow,canonical,lowPart,high,Int.emod_emod,and_assoc]


open ClassicalGame (action)

def beforeReduce (a : Sign44.Matrix) (sk : Sign44.Secrets) (y : Sign44.Vector) (c : Sign44.Challenge) : Sign44.Vector :=
  Sign44.flatten (fun row j => Sign44.mat a y row j - action (sk.s2 row) c.val j)

theorem safeProducts (a : Sign44.Matrix) (sk : Sign44.Secrets) (y : Sign44.Vector) (c : Sign44.Challenge) :
    ∀ i, admissible (beforeReduce a sk y c i)
      (Sign44.adjust (Sign44.relation a sk) c i) := by
  intro i
  let row : Sign44.Row := ⟨i.val / 256,by omega⟩
  let j : Transform.Index := ⟨i.val % 256,by omega⟩
  have h := Sign44.actionSmall _ (sk.second row) c j
  have b := (Sign44.coeffs a row (Sign44.reduce y) j).isLt
  dsimp only [beforeReduce,Sign44.flatten,Sign44.mat,Sign44.adjust,admissible,center]
  dsimp only [row,j] at h b
  omega

theorem lowerBound (i : Wire.ProfileId) (msg : Seeded.Bytes (Codec44.capacity i)) (j : Fin 1024) :
    -524091 ≤ Sign44.lower i msg j ∧ Sign44.lower i msg j ≤ 524091 := by
  obtain ⟨hw,cap⟩ := Codec44.intervals i
  have lt := (Codec44.digits i msg j).isLt
  unfold Wire.radix at lt
  have h := Codec44.digitBound (Codec44.digits i msg j).val (Wide.halfRadix i)
    (Codec44.width i) (Sign44.lower i msg j) (Int.natCast_pos.mpr hw)
    (by omega) (by omega) (by
      change Sign44.lower i msg j ≤ _ ∧ _ < Sign44.lower i msg j + _
      omega)
  rw [← Int.natCast_mul] at h
  omega

def finish44 (w : Nat) (lo z r v : Sign44.Vector) (seed : Sign44.Seeds) : Option Sign44.Signature :=
  if edges 130993 w lo z ∧ postcheck 95232 78 44 80 r v then
    some (seed,z,hints 95232 44 r v)
  else none

theorem finishEq (a : Sign44.Matrix) (sk : Sign44.Secrets) (f : Sign44.Expand)
    (i : Wire.ProfileId) (msg : Seeded.Bytes (Codec44.capacity i))
    (x : Sign44.Mask (Codec44.width i + 156)) (seed : Sign44.Seeds) :
    let lo := Sign44.lower i msg
    let y := Sign44.maskAt lo x
    finish44 (Codec44.width i) lo (Sign44.respond y sk (f seed))
      (beforeReduce a sk y (f seed)) (Sign44.adjust (Sign44.relation a sk) (f seed)) seed =
      Sign44.check a sk f lo x seed := by
  let lo := Sign44.lower i msg
  let y := Sign44.maskAt lo x
  let z := Sign44.respond y sk (f seed)
  have width : 0 < Codec44.width i ∧ Codec44.width i ≤ 524091 :=
    ⟨(Codec44.intervals i).1,Nat.le_trans (Nat.div_le_self _ _) (by decide)⟩
  have raw (j) : -8380417 ≤ z j ∧ z j < 8380417 := by
    have b := lowerBound i msg j
    have d := (Sign44.displacement sk f seed j).property
    simp only [Sign44.displacement] at d
    dsimp only [z,y,lo,Sign44.respond,Sign44.maskAt]
    have := (x j).isLt
    omega
  obtain ⟨he,pass⟩ := post44 (safeProducts a sk y (f seed))
  have edge := edgesEq (lo := lo) (limit := 130993) (by decide) width (lowerBound i msg) raw
  have reduced : canonical (beforeReduce a sk y (f seed)) =
      Sign44.flatten (Sign44.residual a sk.s2 y (f seed)) := rfl
  change finish44 (Codec44.width i) lo z (beforeReduce a sk y (f seed))
    (Sign44.adjust (Sign44.relation a sk) (f seed)) seed = Sign44.check a sk f lo x seed
  unfold finish44
  simp only [edge,pass,he,reduced]
  dsimp only [Sign44.check,Sign44.after]
  split
  · rename_i yes
    rw [if_pos yes.1.1,if_pos (And.intro yes.2 yes.1.2)]
  · rename_i no
    split
    · rename_i h
      exact (if_neg (fun he => no ⟨⟨h,he.2⟩,he.1⟩)).symm
    · rfl

#print axioms edgesEq
#print axioms post44
#print axioms post65
#print axioms safeProducts
#print axioms lowerBound
#print axioms finishEq
end
end LatticePost.Reference
