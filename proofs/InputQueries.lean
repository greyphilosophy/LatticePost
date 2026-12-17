import ColumnBound

/-! Arithmetic for the coefficient-query bounds. The Fourier and
    dimension arguments are mathematical proofs in docs/input-queries.md. -/
namespace LatticePost.InputQueries
set_option exponentiation.threshold 42000
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def q : Nat := 8380417

/-- Bound the number of nonzero dual vectors with a specified set of r
    active frequencies. At least 1 / windows of the cyclic windows fit. -/
def sparse (k r : Nat) :=
  let m := k*r/256
  let gap := 256*(m+1) - k*r
  let windows := (256*(m+1) + gap - 1) / gap
  if m = 0 then 0 else windows * (6*r*q)^m

/-- Accumulate the second moment over ranks 1 to r. The second input to
    the recursive step is C(256,r-1) * 9^(1280-5*(r-1)). -/
def accumulate (k : Nat) : Nat → Nat × Nat
  | 0 => (0,9^1280)
  | r+1 =>
    let prev := accumulate k r
    let factor := prev.2 * (256-r) / ((r+1)*9^5)
    (prev.1 + factor * sparse k (r+1),factor)

def dualMass (k : Nat) := (accumulate k 256).1

theorem decision :
    32^2 * dualMass 85 < 7^2 * 9^1280 ∧
    2^260 * dualMass 10 < 9^1280 := by decide +kernel

/-- With x = 3/2^23, the generating function for all weights is
    (1 + (q-1)x)^1536 < 4^1536. -/
theorem target :
    3*(q-1) < 3*2^23 ∧
    32 * 4^1536 * 2^(23*1103) * 49^1536 < 7 * 3^1103 * q^1536 ∧
    2^129 * 4^1536 * 2^(23*1097) * 49^1536 < 3^1097 * q^1536 ∧
    32 * q^1160 * 49^1536 < 7 * q^1536 ∧
    2^129 * q^1155 * 49^1536 < q^1536 := by decide +kernel

#print axioms decision
#print axioms target
end LatticePost.InputQueries
