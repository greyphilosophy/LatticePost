import RetainedTables
import SetupCompletion65

/-! Count finite prefix setup and a complete padded finite job in one
    experiment. Both setup failures and early trial stops get zero. -/
namespace LatticePost.Completion.Mode65.WithSetup
open Reference.Setup (joint exactPair)
open PointMass (Space total scale)
open Stream (Batch)
open ClassicalGame (Digest tables)
noncomputable section
set_option exponentiation.threshold 100000
set_option maxHeartbeats 1300000
variable {a c n : Nat} (s : Space (Batch 11 1000 16) a)
  (mat : Space (Batch 30 341 16777216) c) (es : Space IndexTable n)
  (aux : Stream.Aux)

def prefixWins (m : Job) (mu : Key → Digest) (t : Nat) :=
  total es.xs fun e =>
    joint (shorts s) (publicPolys mat) fun k =>
      total tables.xs (fun h => finiteScore k.2 (secret k.1)
        (Stream.putIndices aux e) (message m mu k) h t)

theorem exactWins (m : Job) (mu : Key → Digest) (t : Nat) :
    prefixWins s mat es aux m mu t * keyCount =
      mass s mat * finiteWins es aux m mu t := by
  rw [prefixWins,scale,finiteWins,ClassicalGame.scaleL]
  apply congrArg (total es.xs)
  funext e
  exact exactPair (shorts s) (publicPolys mat) _

theorem finiteSetup (m : Job) (mu : Key → Digest) (t : Nat) :
    (usableTables es aux * kept m.idx^t) *
      (2^2301*(256*wins (D m) (G m) (D m-G m) t*population t)) * mass s mat ≤
    (1000*D m^t*2^2301*coins^t) * (prefixWins s mat es aux m mu t * keyCount) +
      (usableTables es aux * kept m.idx^t) * (1000*D m^t*(t*t*population t)) * mass s mat := by
  have h := Nat.mul_le_mul_right (mass s mat) (finiteGeometric es aux m mu t)
  rw [Nat.add_mul,Nat.mul_assoc _ (finiteWins _ _ _ _ _),Nat.mul_comm (finiteWins _ _ _ _ _),
      ← exactWins s mat] at h
  exact h

#print axioms exactWins
#print axioms finiteSetup
end
end LatticePost.Completion.Mode65.WithSetup
