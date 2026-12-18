import RetainedTables
import SetupCompletion44

/-! Count finite prefix setup and a complete padded finite job in one
    experiment. Both setup failures and early trial stops get zero. -/
namespace LatticePost.Completion.Mode44.WithSetup
open Reference.Setup (joint exactPair)
open PointMass (Space total scale)
open Stream (Batch)
open Sign44 (Digest tables)
noncomputable section
set_option exponentiation.threshold 100000
set_option maxHeartbeats 1300000
variable {a c n : Nat} (s : Space (Batch 8 1000 16) a)
  (mat : Space (Batch 16 341 16777216) c) (es : Space IndexTable n)
  (signs : SignsTable)

def prefixWins (m : Job) (mu : Key → Digest) (t : Nat) :=
  total es.xs fun e =>
    joint (shorts s) (publicPolys mat) fun k =>
      total tables.xs (fun h => finiteScore k.2 (secret k.1)
        (Sign44.boundedExpansion signs e) (message m mu k) h t)

theorem exactWins (m : Job) (mu : Key → Digest) (t : Nat) :
    prefixWins s mat es signs m mu t * keyCount =
      mass s mat * finiteWins es signs m mu t := by
  rw [prefixWins,scale,finiteWins,ClassicalGame.scaleL]
  apply congrArg (total es.xs)
  funext e
  exact exactPair (shorts s) (publicPolys mat) _

theorem finiteSetup (m : Job) (mu : Key → Digest) (t : Nat) :
    (usableTables es signs * kept m.idx^t) *
      (2^2280*(286*wins (D m) (G m) (D m-G m) t*population t)) * mass s mat ≤
    (1000*D m^t*2^2280*coins^t) * (prefixWins s mat es signs m mu t * keyCount) +
      (usableTables es signs * kept m.idx^t) * (1000*D m^t*(t*t*population t)) * mass s mat := by
  have h := Nat.mul_le_mul_right (mass s mat) (finiteGeometric es signs m mu t)
  rw [Nat.add_mul,Nat.mul_assoc _ (finiteWins _ _ _ _ _),Nat.mul_comm (finiteWins _ _ _ _ _),
      ← exactWins s mat] at h
  exact h

#print axioms exactWins
#print axioms finiteSetup
end
end LatticePost.Completion.Mode44.WithSetup
