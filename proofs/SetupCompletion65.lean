import SetupPair
import Geometric65

/-! Same-key completion in the ideal-table job experiment after finite
    prefix setup. Failed setup contributes zero to every job count. -/
namespace LatticePost.Completion.Mode65.WithSetup
open Reference.Setup
open PointMass (Space total product)
open Stream (Batch)
open ClassicalGame (Expand Digest seeds tables)
open Wide (bundles)
noncomputable section
set_option exponentiation.threshold 100000
set_option maxHeartbeats 1200000
variable {a c : Nat}
  (s : Space (Batch 11 1000 16) a) (mat : Space (Batch 30 341 16777216) c)

def shorts : BatchSpec 11 1000 16 9 a (9^2816) :=
  ⟨Seeded.shortWord,fun _ => 0,s,keySet⟩

def publicPolys : BatchSpec 30 341 16777216 8380417 c (8380417^7680) :=
  ⟨Seeded.matrixWord,fun _ => 0,mat,matrices⟩

def mass := kept (shorts s) * kept (publicPolys mat)

theorem retainedMass :
    (a*c)*((2^277-1)*(2^577-1)) ≤ mass s mat * (2^277*2^577) :=
  retainedPair (shorts s) (publicPolys mat) _ _ (small65 s) (matrix65 mat)

def trials (m : Job) (mu : Key → Digest) (f : Expand) (t : Nat) :=
  joint (shorts s) (publicPolys mat) fun k =>
    Job.count bundles.xs seeds.xs tables.xs (rule f k) (message m mu k) t

def keyCount := 9^2816 * 8380417^7680

theorem exactTrials (m : Job) (mu : Key → Digest) (f : Expand) (t : Nat) :
    trials s mat m mu f t * keyCount = mass s mat * completed m mu f t :=
  exactPair (shorts s) (publicPolys mat) _

theorem completion (m : Job) (mu : Key → Digest) (f : Expand)
    (nd : ∀ v, ((f v).val.map Prod.fst).Nodup) (t : Nat) :
    2^2301 * (256*wins (D m) (G m) (D m-G m) t*population t) * mass s mat ≤
      1000*D m^t * (2^2301*(trials s mat m mu f t * keyCount) +
        t*t*population t * mass s mat) := by
  have h := Nat.mul_le_mul_right (mass s mat) (geometricTable m mu f nd t)
  rw [Nat.mul_assoc (1000*D m^t),Nat.add_mul,Nat.mul_assoc (2^2301) (completed m mu f t),
      Nat.mul_comm (completed _ _ _ t),← exactTrials s mat] at h
  exact h

#print axioms retainedMass
#print axioms exactTrials
#print axioms completion
end
end LatticePost.Completion.Mode65.WithSetup
