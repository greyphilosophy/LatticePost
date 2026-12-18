import Hardness.LoggedNumbers

/-! Rational comparisons for the second moment, packing and code argument.
The rank, Fourier and conditioning steps remain outside this file. -/
namespace LatticePost.ResponseCost
open Logged
set_option exponentiation.threshold 90000
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def scale : Nat := 256*6915
def tiny (l bits : Nat) :=
   (scale * l^5 * 2^bits, (l^4-scale)*(l^5-256))

theorem adviceBounds :
    modulus^6 < 6915 * (16*120001)^6 ∧
    (tiny 1655 22).1 < (tiny 1655 22).2 ∧
    (tiny 523699 55).1 < (tiny 523699 55).2 := by decide +kernel

theorem fixedList : 2^3265 * (16*120001)^1536 < modulus^1536 := by decide +kernel

theorem finishBounds : 4 * (1280*256*512 + 2^22) < 2^30 ∧
    2^248 * 48^200 * 2^235 < 256^200 ∧
    4 * (248*256*2^16 + 2^24) + 2^30 < 2^40 := by decide +kernel

-- At most 207 differing transmitted bits. Bound the sum by its last
-- term times 1.01, using a descending ratio smaller than 1/200.
theorem packedBound : 200*207 < 2*(25600-207+1) ∧
    200*100 < 199*101 ∧
    64 * 101 * words^2 * binom 25600 207 * 2^207 * 4^110 * top^214 <
      100 * bottom^214 := by decide +kernel

-- An explicit list is sufficient. The recurrence used to discover it
-- is not a premise. Each entry is a coefficient times its binomial.
def weights : List Nat := [
  1, 179, 15724, 902876, 38080480, 1256741816, 33754563724, 757586102684,
  14474247934306, 238549436007550, 3423291400378244, 43041480912663316,
  475720516412184776, 4623371580508540384, 39370706633967812420,
  291053398052352333364, 1831432444393981517561, 9388090792486061350531,
  34651762857759869228464, 41848697635107644946800]

def adj (i left right : Nat) := (594-i)*left + (i+1)*right
def common := falling 593 19

def checkV (i prev : Nat) : List Nat → Bool
| [] => true
| u::us =>
    decide (177*u ≤ adj i prev (us.headD 0)) &&
    decide (common % binom 593 i = 0) && decide (0 < binom 593 i) &&
    checkV (i+1) u us

def constant (i prev : Nat) : List Nat → Nat
| [] => 0
| u::us => u * (adj i prev (us.headD 0) - 177*u) * (common / binom 593 i)
          + constant (i+1) u us

theorem codeBound : weights.length = 20 ∧ 593-2*208 = 177 ∧
    checkV 0 0 weights = true ∧ 0 < common ∧
    2*208*weights.sum^2 * common < 2^119 * constant 0 0 weights := by decide +kernel

def listNum := 101 * binom 25600 15
def listDen := 100 * binom 118 15
theorem radiusBound : 200 * 118 < 25586 ∧
    1000 * (((2^(51-6)+1)*words + cap * 2^51) * listDen +
          (cap/2) * listNum * 2^51) < 184 * (words * 2^51) * listDen := by decide +kernel

theorem frequent {total wins cheap : Nat}
    (half : total ≤ 2*wins) (bound : 1000*cheap < 184*total) :
    632*wins < 1000*(wins-cheap) := by omega

theorem winBound :
    100 * ((2^(51-6)+1)*words + (cap + (cap/2)*2^119) * 2^51) <
      41 * (words * 2^51) := by decide +kernel

theorem consequence {total wins cheap : Nat}
    (half : total ≤ 2*wins) (bound : 100*cheap < 41*total) :
    18*wins < 100*(wins-cheap) := by omega

theorem reserve {w r : Nat} (calls : 4 ≤ r) (gates : 594 ≤ w) :
    2^24+594 ≤ w + 2^22*r := by omega

#print axioms adviceBounds
#print axioms fixedList
#print axioms finishBounds
#print axioms packedBound
#print axioms codeBound
#print axioms radiusBound
#print axioms frequent
#print axioms winBound
#print axioms consequence
#print axioms reserve
end LatticePost.ResponseCost
