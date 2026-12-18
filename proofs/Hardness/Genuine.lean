import Hardness.Publication
import HonestVerification

/-! The publication map is the identity on genuine signing attempts. -/
namespace LatticePost.Barrier
open PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded Stream Wire
noncomputable section
set_option exponentiation.threshold 66000

theorem unchanged (a : Matrix) (x : Witness) (f : Expand) :
    published (actual a (publicKey x a) f) (real (Wide.honest a (Recovery.secrets x) f)) =
      real (Wide.honest a (Recovery.secrets x) f) := by
  funext m d v h
  simp only [published,real,Wide.honest]
  generalize ho : (ClassicalGame.check (w := Wide.width m.idx) a (Recovery.secrets x)
    f m.lo (d m.idx) (h (Wide.point a m d))) = res
  cases res with
  | none => rfl
  | some s =>
    have hh := Audit.acceptedPoint a x f m d _ s ho
    simp only [Option.map_some,stamp,actual,hh.2,← hh.1]

#print axioms Audit.acceptedPoint
#print axioms unchanged
end
end LatticePost.Barrier
