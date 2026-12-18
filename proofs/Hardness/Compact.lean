import Hardness.Claim

/-! Eliminate the local-work dimension symbolically on the full adaptive game.
    Extra local work changes only branches that would have halted for lack of work.
    No monotonicity in read or signing limits is assumed. -/
namespace LatticePost.Fixed
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded Stream Wire
noncomputable section
set_option exponentiation.threshold 66000
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LinearOrder R] [OrderedRing R]

omit [OrderedRing R] in
theorem keepPositive (ok : Prop) {x : R} (h : 0 ≤ x) : 0 ≤ killed ok x := by
  unfold killed; split
  · exact h
  · exact Preorder.le_refl _

omit [OrderedRing R] in
theorem keepMono (ok : Prop) {x y : R} (h : x ≤ y) : killed ok x ≤ killed ok y := by
  unfold killed; split
  · exact h
  · exact Preorder.le_refl _

variable (s : R) (p : Program) (a : Matrix) (rho : Seed) (pub : Ordinary.Public)
variable (sk : Witness) (f : Source)

theorem positiveRun (fuel w r t pc : Nat) (past : Issued Payload) (u : State R) :
    0 ≤ run s p a rho pub sk f fuel w r t pc past u := by
  induction fuel generalizing w r t pc past u with
  | zero => rw [run]; exact Preorder.le_refl _
  | succ fuel ih =>
    rw [run]
    split
    · exact Preorder.le_refl _
    · split
      · apply sumPos
        intro j
        cases event j with
        | halt => exact Preorder.le_refl _
        | packet => exact keepPositive _ (positiveEnergy _ _)
        | probe =>
          by_cases stop : r = 0
          · simp only [if_pos stop]; exact Preorder.le_refl _
          · simp only [if_neg stop]
            apply ih
        | sign =>
          by_cases stop : t = 0
          · simp only [if_pos stop]; exact Preorder.le_refl _
          · simp only [if_neg stop]
            apply meanPos; intro x; apply meanPos; intro z; apply keepPositive; apply ih
      · exact Preorder.le_refl _

theorem runMono (fuel w w' r t pc : Nat) (past : Issued Payload) (u : State R) (le : w ≤ w') :
    run s p a rho pub sk f fuel w r t pc past u ≤
    run s p a rho pub sk f fuel w' r t pc past u := by
  induction fuel generalizing w w' r t pc past u with
  | zero => rw [run,run]; exact Preorder.le_refl _
  | succ fuel ih =>
    have hn := positiveRun s p a rho pub sk f (fuel+1) w' r t pc past u
    rw [run] at hn
    rw [run,run]
    cases z : p[pc]? with
    | none => exact Preorder.le_refl _
    | some k =>
      by_cases h : Paid.localPrice k ≤ w
      · have h' := Nat.le_trans h le
        simp only [if_pos h,if_pos h']
        apply sumLe
        intro j
        cases event j with
        | halt | packet => exact Preorder.le_refl _
        | probe =>
          by_cases stop : r = 0
          · simp only [if_pos stop]; exact Preorder.le_refl _
          · simp only [if_neg stop]
            apply ih; exact Nat.sub_le_sub_right le _
        | sign =>
          by_cases stop : t = 0
          · simp only [if_pos stop]; exact Preorder.le_refl _
          · simp only [if_neg stop]
            apply avgLe; intro x; apply avgLe; intro d; apply keepMono
            apply ih; exact Nat.sub_le_sub_right le _
      · rw [z] at hn
        simp only [if_neg h]
        exact hn

theorem probabilityMono {w w' r t : Nat} (le : w ≤ w') :
    probability s p w r t ≤ probability s p w' r t := by
  unfold probability score sampleRaw
  apply avgLe; intro u
  apply avgLe; intro z
  apply avgLe; intro mat
  apply avgLe; intro small
  apply avgLe; intro xi
  apply avgLe; intro root
  apply keepMono
  apply avgLe; intro h
  apply runMono
  exact Nat.sub_le_sub_right le _

def maxLocal (r t : Nat) := 2^128 - (r*2^22 + t*2^26)
def Edge : Prop :=
  ∀ (F : Type) [Field F] [LinearOrder F] [OrderedRing F] (c : F),
    0 < c → 2*c*c = 1 → ∀ (prog : Program) (r t : Nat),
      fits prog (maxLocal r t) r t → 2 * probability c prog (maxLocal r t) r t < 1

theorem tighten {w r t : Nat} (ok : fits p w r t) :
    w ≤ maxLocal r t ∧ fits p (maxLocal r t) r t := by
  obtain ⟨h,k,b⟩ := ok
  unfold FullColumn.original at b
  rw [Nat.add_assoc] at b
  have le := Nat.le_sub_of_add_le b
  refine ⟨le,h,Nat.le_trans k le,?_⟩
  unfold FullColumn.original maxLocal
  rw [Nat.add_assoc, Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left _ w) b)]
  exact Nat.le_refl _

theorem finish (h : Edge) : Hard := by
  intro F _ _ _ c pos half prog w r t fit
  obtain ⟨le,ok⟩ := tighten prog fit
  have hm := probabilityMono c prog (r := r) (t := t) le
  have h2 : (0 : F) ≤ 2 := by
    have a := natPos (R := F) 2
    rw [Semiring.ofNat_eq_natCast 2]; exact a
  exact Preorder.lt_of_le_of_lt (OrderedRing.mul_le_mul_of_nonneg_left hm h2)
    (h F c pos half prog r t ok)

theorem boundary : Hard ↔ Edge :=
  ⟨fun h F _ _ _ c pos half prog r t ok => h F c pos half prog _ r t ok, finish⟩

#print axioms positiveRun
#print axioms runMono
#print axioms probabilityMono
#print axioms finish
#print axioms boundary
end
end LatticePost.Fixed
