import FinishModel
import HonestVerification

/-! The integer checks and hint count in finish_trial, mode 65.
    The response bound follows from the chosen payload intervals. -/
namespace LatticePost.Reference.Mode65
open PointMass Transform ClassicalGame Classical
open Wide.ForgeryGame (lo)
noncomputable section
set_option maxHeartbeats 1300000

def beforeReduce (a : Matrix) (sk : Secrets) (y : ClassicalGame.Vector) (c : Challenge) :=
  flatten (fun row j => mat a y row j - action (sk.s2 row) c.val j)

theorem safeProducts (a : Matrix) (sk : Secrets) (y : ClassicalGame.Vector) (c : Challenge) :
    ∀ i, admissible (beforeReduce a sk y c i) (adjust (relation a sk) c i) := by
  intro i
  let row : Row := ⟨i.val / 256,by omega⟩
  let j : Index := ⟨i.val % 256,by omega⟩
  have h := actionSmall _ (sk.second row) c j
  have b := (coeffs a row (ClassicalGame.reduce y) j).isLt
  dsimp only [beforeReduce,flatten,mat,adjust,admissible,center]
  dsimp only [row,j] at h b
  omega

def lower (p : Wire.Payload) := lo (Wire.asFrame p)

theorem lowerBound (p : Wire.Payload) (j : Fin 1280) :
    -524091 ≤ lower p j ∧ lower p j ≤ 524091 := by
  have h := Wire.boxBound (Wire.asFrame p) (lower p) (by
    intro k
    have good := (Wide.sizes (Wire.asFrame p).idx).1
    unfold lower
    omega)
  exact h j

def finish (w : Nat) (lo z : ClassicalGame.Vector) (r v : Image)
    (seed : Seeds) : Option Signature :=
  if edges 524091 w lo z ∧ postcheck 261888 196 16 55 r v then
    some (seed,z,hints 261888 16 r v)
  else none

theorem finishEq (a : Matrix) (sk : Secrets) (f : Expand)
    (p : Wire.Payload) (x : Mask (Wide.source p.idx)) (seed : Seeds) :
    let w := Wide.width p.idx
    let y := maskAt (w := w) (lower p) x
    finish w (lower p) (respond y sk (f seed))
      (beforeReduce a sk y (f seed)) (adjust (relation a sk) (f seed)) seed =
      ClassicalGame.check (w := w) a sk f (lower p) x seed := by
  let w := Wide.width p.idx
  let y := maskAt (w := w) (lower p) x
  let z := respond y sk (f seed)
  have width : 0 < w ∧ w ≤ 524091 :=
    ⟨(Wide.sizes p.idx).1,Nat.div_le_self _ _⟩
  have raw (j) : -8380417 ≤ z j ∧ z j < 8380417 := by
    have b := lowerBound p j
    have d := (displacement sk f seed j).property
    simp only [displacement] at d
    dsimp only [z,y,respond,maskAt]
    have hi : (x j).val < w+392 := (x j).isLt
    omega
  obtain ⟨he,pass⟩ := post65 (safeProducts a sk y (f seed))
  have edge := edgesEq (lo := lower p) (limit := 524091) (by decide) width (lowerBound p) raw
  have reduced : canonical (beforeReduce a sk y (f seed)) =
      flatten (residual a sk.s2 y (f seed)) := rfl
  have box (h : inBox w (lower p) z) : ∀ j, -524091 ≤ z j ∧ z j ≤ 524091 :=
    Wire.boxBound (Wire.asFrame p) z h
  change finish w (lower p) z (beforeReduce a sk y (f seed))
    (adjust (relation a sk) (f seed)) seed = ClassicalGame.check (w := w) a sk f (lower p) x seed
  unfold finish
  simp only [edge,pass,he,reduced]
  dsimp only [ClassicalGame.check,after]
  split
  · rename_i yes
    rw [if_pos yes.1.1,if_pos yes.2]
  · rename_i no
    split
    · rename_i h
      exact (if_neg (fun he => no ⟨⟨h,box h⟩,he⟩)).symm
    · rfl

#print axioms safeProducts
#print axioms lowerBound
#print axioms finishEq
end
end LatticePost.Reference.Mode65
