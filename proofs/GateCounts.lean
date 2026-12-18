import RankLoss
import FiniteYield

/-! Count mask preimages without normalizing or rounding the gate
    probability. D and G count masks and in-box responses respectively. -/
namespace LatticePost.Completion
open PointMass
open ClassicalGame (prodSum)
open Classical
noncomputable section
variable {X Y Z : Type} {n m k b w : Nat}

theorem gateLower {num den : Nat} (keys : Space X n) (boxes : Space Y k) (matrices : Space Z m)
    (hit : X × Y → Z → Prop) (s : X × Z → Nat)
    (prior : num*(n*k)*m ≤ den * total (product keys boxes).xs
      (fun p => total matrices.xs (fun a => bit (hit p a))))
    (each : ∀ x a, total boxes.xs (fun y => bit (hit (x,y) a)) ≤ s (x,a)) :
    (product keys matrices).xs.length * num * k ≤
      total (product keys matrices).xs s * den := by
  rw [prodSum] at prior
  rw [(product _ _).size,prodSum,Nat.mul_comm _ den]
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans prior (Nat.mul_le_mul_left _ ?_))
  · ac_rfl
  · apply monotone
    intro x
    rw [commute boxes.xs matrices.xs]
    exact monotone matrices.xs (each x)

theorem gateUpper (pos : 0 < w) (lo : Vec n) (z : Tuple n b → Vec n)
    (inj : ∀ x y, z x = z y → x = y)
    (hit : Tuple n b → Prop) [DecidablePred hit]
    (inside : ∀ x, hit x → inBox w lo (z x)) :
    total (tuples n b).xs (fun x => bit (hit x)) ≤ w^n := by
  let code (x : Tuple n b) (i : Fin n) : Fin w :=
    ⟨(z x i - lo i).toNat % w,Nat.mod_lt _ pos⟩
  have value (x : Tuple n b) (pass : bit (hit x) ≠ 0) (i : Fin n) :
      z x i = lo i + (code x i).val := by
    have h : hit x := by
      apply byContradiction
      intro no; simp [bit,no] at pass
    have guard := inside x h i
    dsimp only [code]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine projection _ (tuples n b).once _ (by intro x; unfold bit; split <;> decide)
    (tuples n w) code ?_
  intro x y hx hy same
  apply inj
  funext i
  rw [value x hx,value y hy,same]

theorem rationalBatch {num den : Nat} {A C : Type} (keys : List A) (D G : Nat) (s : C → A → Nat)
    (fit : G ≤ D) (cap : ∀ c k, s c k ≤ G)
    (mean : ∀ c, keys.length * num * G ≤ total keys (s c)*den) (cs : List C) :
    keys.length * num * (cs.length*G*D^cs.length) ≤
      (D+cs.length*G) * (total keys (fun k => firstHit D s k cs) * den) := by
  have h := sequenceBound keys D G s cap mean cs
  have g := geometric G (D-G) cs.length
  rw [Nat.add_sub_of_le fit] at g
  refine Nat.le_trans (Nat.mul_le_mul_left _ g) ?_
  rw [Nat.mul_left_comm (keys.length*num)]
  exact Nat.mul_le_mul_left _ h

#print axioms gateLower
#print axioms gateUpper
#print axioms rationalBatch
end
end LatticePost.Completion
