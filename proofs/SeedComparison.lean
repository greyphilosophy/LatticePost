import SeedTransfer
import QuantumCollision

/-! The ordinary reader gets the seeded public key and public matrix
    function. It uses independent private reference tables for setup queries. -/
namespace LatticePost.Seeded
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

variable {q t k : Nat} (g : Strategy b R q t k)

def publicReader (rho : Seed) (mat : PublicTable) (p : Ordinary.Public) :=
  avg worlds.xs fun w => keyOnly (wrap g (rho,mat,w)) (mat rho) p

def ordinarySuccess :=
  generated (fun _ rho mat sk => publicReader g rho mat (publicKey sk (mat rho)))

def decision := advantage (mixture contexts.xs (wrap g))
def collisionEvent := avg contexts.xs fun c => uniform (pairScore (wrap g c))
def pairSuccess := avg contexts.xs fun c => uniform (collisionScore (wrap g c))

theorem publicSame (rho : Seed) (mat : PublicTable) (a : Matrix) (p : Ordinary.Public)
    (w : World) :
    keyOnly (wrap g (rho,put mat rho a,w)) a p = keyOnly (wrap g (rho,mat,w)) a p := by
  unfold keyOnly reader
  rw [(wrapped g rho mat a w).1,(wrapped g rho mat a w).2]
  rfl

theorem ordinaryLaw :
    ordinarySuccess g = avg contexts.xs fun c => structured (rounded (wrap g c)) := by
  rw [ordinarySuccess,setupLaw]
  have eq (rho : Seed) (mat : PublicTable) (a : Matrix) (sk : Witness) :
      publicReader g rho (put mat rho a) (publicKey sk (put mat rho a rho)) =
        avg worlds.xs fun w =>
          rounded (wrap g (rho,mat,w)) a (Recovery.sampleRelation a sk) := by
    have h : put mat rho a rho = a := by simp [put]
    unfold publicReader
    rw [h]
    simp only [publicSame]
    rfl
  unfold planted structured
  simp only [contexts,productMean,eq,avgConst _ pos32,avgConst _ pos64,avgConst _ posWorld]
  simp only [avgSwap setups.xs worlds.xs,avgSwap witnesses.xs worlds.xs]
  rfl

theorem collisions : collisionEvent g ≤ pairSuccess g :=
  avgLe contexts.xs fun c => collisionBound (wrap g c)

/-- The exact charged event includes a winning final submission. -/
theorem comparison (hq : q ≤ 2^125) (ht : t ≤ 2^104) :
    seeded g ≤ ordinarySuccess g + 2 * decision g + collisionEvent g +
      (Nat.cast (2^918 : Nat) : R)⁻¹ + setupLoss R k := by
  rw [ordinaryLaw]
  exact Preorder.le_trans (transfer g) (OrderedAdd.add_le_add
    (averaged contexts.xs (wrap g) posContext hq ht) (Preorder.le_refl _))

/-- The looser collision term has a judge that only compares two frames.
    All score terms are evaluations of explicit games. -/
theorem seededReduction (hq : q ≤ 2^125) (ht : t ≤ 2^104) :
    seeded g ≤ ordinarySuccess g + 2 * decision g + pairSuccess g +
      (Nat.cast (2^918 : Nat) : R)⁻¹ + setupLoss R k := by
  refine Preorder.le_trans (comparison g hq ht) ?_
  exact OrderedAdd.add_le_add (OrderedAdd.add_le_add
    (OrderedAdd.add_le_add (Preorder.le_refl _) (collisions g)) (Preorder.le_refl _))
    (Preorder.le_refl _)

#print axioms ordinaryLaw
#print axioms comparison
#print axioms seededReduction
end
end LatticePost.Seeded
