import SetupPair
import Geometric44

/-! Same-key completion in the ideal-table job experiment after finite
    prefix setup. Failed setup contributes zero to every job count. -/
namespace LatticePost.Completion.Mode44.WithSetup
open Reference.Setup
open PointMass (Space total product)
open Stream (Batch)
open Sign44 (Expand Digest seeds tables)
open Sign44 (bundles)
noncomputable section
set_option exponentiation.threshold 100000
set_option maxHeartbeats 1200000
variable {a c : Nat}
  (s : Space (Batch 8 1000 16) a) (mat : Space (Batch 16 341 16777216) c)

def shorts : BatchSpec 8 1000 16 5 a (5^2048) :=
  ⟨short44,fun _ => 0,s,keySet⟩

def publicPolys : BatchSpec 16 341 16777216 8380417 c (8380417^4096) :=
  ⟨Seeded.matrixWord,fun _ => 0,mat,matrices⟩

def mass := kept (shorts s) * kept (publicPolys mat)

theorem retainedMass :
    (a*c)*((2^2181-1)*(2^578-1)) ≤ mass s mat * (2^2181*2^578) :=
  retainedPair (shorts s) (publicPolys mat) _ _ (small44 s) (matrix44 mat)

def trials (m : Job) (mu : Key → Digest) (f : Expand) (t : Nat) :=
  joint (shorts s) (publicPolys mat) fun k =>
    Job.count bundles.xs seeds.xs tables.xs (rule f k) (message m mu k) t

def keyCount := 5^2048 * 8380417^4096

theorem exactTrials (m : Job) (mu : Key → Digest) (f : Expand) (t : Nat) :
    trials s mat m mu f t * keyCount = mass s mat * completed m mu f t :=
  exactPair (shorts s) (publicPolys mat) _

theorem completion (m : Job) (mu : Key → Digest) (f : Expand)
    (nd : ∀ v, ((f v).val.map Prod.fst).Nodup) (t : Nat) :
    2^2280 * (286*wins (D m) (G m) (D m-G m) t*population t) * mass s mat ≤
      1000*D m^t * (2^2280*(trials s mat m mu f t * keyCount) +
        t*t*population t * mass s mat) := by
  have h := Nat.mul_le_mul_right (mass s mat) (geometricTable m mu f nd t)
  rw [Nat.mul_assoc (1000*D m^t),Nat.add_mul,Nat.mul_assoc (2^2280) (completed m mu f t),
      Nat.mul_comm (completed _ _ _ t),← exactTrials s mat] at h
  exact h

#print axioms retainedMass
#print axioms exactTrials
#print axioms completion
end
end LatticePost.Completion.Mode44.WithSetup
