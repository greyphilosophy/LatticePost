import HintTail

/-! Apply the two error allowances separately. An adjustment outside
    its allowed interval can invalidate an otherwise light hint. -/
namespace LatticePost.Completion.Variance
open PointMass Classical
open ClassicalGame (scaleL)
variable {N l : Nat}
set_option maxHeartbeats 1400000

theorem twoLosses {n ok miss tail D R P pct : Nat} (pos : 0 < D)
    (margin : 1000*(R*10^11+P*D)+pct*D*10^11 ≤ 1000*D*10^11)
    (hints : miss*D ≤ n*R) (high : 10^11*tail ≤ n*P) (cover : n ≤ ok+(miss+tail)) :
    pct*n ≤ 1000*ok := by
  apply costMargin (Nat.mul_pos pos (by decide : 0 < 10^11)) margin
  have one := Nat.mul_le_mul_right (10^11) hints
  have two := Nat.mul_le_mul_right D high
  rw [Nat.mul_right_comm (10^11),Nat.mul_comm (10^11*D)] at two
  refine Nat.le_trans (Nat.mul_le_mul_right _ cover) ?_
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.add_le_add one two)
      (Nat.le_of_eq (by rw [Nat.mul_add n]; ac_rfl)))) _

def tailCount (v : Column N → Fin N → Int) (γ : Nat) (x : Column N) :=
  total (letters N) (fun i => bit (γ ≤ (v x i).natAbs))

theorem allowance (v : Column N → Fin N → Int) (f : Column N → Fin N → Fin l → Nat)
    (good : Column N × Tuple N l → Prop) (γ h M P V d b pct : Nat)
    (pos : 0 < l) (gap : N*M+d ≤ l*h) (room : 0 < (d+b)*(d+b))
    (margin : 1000*((V+l*(N*M)+b*b)*10^11+N*P*((d+b)*(d+b)))+
        pct*((d+b)*(d+b))*10^11 ≤ 1000*((d+b)*(d+b))*10^11)
    (binary : ∀ x i y, f x i y ≤ 1)
    (cap : ∀ x i, hits (f x i) ≤ (v x i).natAbs)
    (stats : ∀ i, estimates (points N 8192) (fun x => v x i) γ M P)
    (variance : spread (points N 8192) (absTotal v) ≤
      (points N 8192).length*(points N 8192).length*(V:Int))
    (ok : ∀ p, (∀ i, -(γ : Int) < v p.1 i ∧ v p.1 i < γ) →
      countHints f p < h → good p) :
    pct*(restricted N l).xs.length ≤ 1000*total (restricted N l).xs (fun p => bit (good p)) := by
  let xs := (restricted N l).xs
  have tail : 10^11*total xs (fun p => tailCount v γ p.1) ≤ xs.length*(N*P) := by
    apply combineCosts xs (fun p i => bit (γ ≤ (v p.1 i).natAbs)) _ P
    intro i
    exact tailTotal (tuples N 8192) (tuples N l) (fun x => bit (γ ≤ (v x i).natAbs)) (stats i).2
  refine twoLosses room margin
    (weightTail v f pos h M V d b gap binary cap (fun i => (stats i).1) variance) tail ?_
  rw [← plus,← plus,← Nat.mul_one (restricted N l).xs.length,← PointMass.constant]
  apply monotone
  intro p
  by_cases light : countHints f p < h
  · by_cases bounded : ∀ i, -(γ:Int) < v p.1 i ∧ v p.1 i < γ
    · rw [bit,if_pos (ok p bounded light)]
      exact Nat.le_add_right _ _
    · obtain ⟨i,hi⟩ := Classical.not_forall.mp bounded
      have h := termLe (letters N) (fun j => bit (γ ≤ (v p.1 j).natAbs)) ((digits N).all i)
      have one : bit (γ ≤ (v p.1 i).natAbs) = 1 := if_pos (by omega)
      dsimp only at h
      rw [one] at h
      unfold tailCount
      omega
  · have one : bit (h ≤ countHints f p) = 1 := if_pos (by omega)
    rw [one]
    omega

#print axioms twoLosses
#print axioms allowance
end LatticePost.Completion.Variance
