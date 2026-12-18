import Std

/-! Exact endpoint checks. All probability comparisons are cross-multiplied.
    The distributional argument and the counting of frequency constraints
    are separate obligations. None of these numbers is a computational hardness axiom. -/
namespace LatticePost.Logged
set_option exponentiation.threshold 90000
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

def falling (n : Nat) : Nat → Nat
| 0 => 1
| k+1 => (n-k)*falling n k

def binom (n j : Nat) := falling n j / falling j j
def words := 2^49 * binom 256 49
def modulus : Nat := 8380417
def cap : Nat := 2^106

theorem sizes : words = 68486703327623956089204606554598213090738065566252813145704759296000 ∧
    14^256 < modulus^43 ∧ 2^225 < words ∧ words < 2^226 := by decide +kernel

theorem work (w r t : Nat) (budget : w + 2^22*r + 2^26*t ≤ 2^128) : r+t ≤ cap := by
  unfold cap
  omega

def shell : Nat := 16 * (2*925184+1) + (4+1)*(2*261889)
def top := 9^5 * shell^6 + (16*modulus)^6
def bottom := 9^5 * (16*modulus)^6
def variations := binom 1280 66 * 2096365^66

theorem rareKeys : words^2 * variations * 4^110 * top^214 * 2^187 < bottom^214 := by
  decide +kernel

-- Error terms share denominator 2^512. The hidden-prefix guessing
-- bounds and the short expansion observations are counted separately.
def errors := 2^(512-187) + (cap+1)^2 * 2^(512-392) + cap^2 * 2^(512-264) +
  2*(cap+1)^2 + 2*cap^2*2^(512-384) + 2^(512-384)
theorem exception : errors * 2^51 < 2^512 := by decide +kernel

-- Forward recurrence. Entry j counts n-byte strings with j accepted
-- indices, with j=0 first. Only 21 index bytes are used here.
def advance : List Nat → Nat → Nat → List Nat
| [], _, carry => [carry]
| v::vs,j,carry => ((48-j)*v+carry) :: advance vs (j+1) ((208+j)*v)
def histogram : Nat → List Nat
| 0 => [1]
| n+1 => advance (histogram n) 0 0

def factor : Nat := falling 22 22
def weighted : List Nat → Nat → Nat
| [],_ => 0
| v::vs,j =>
    v * binom (207+j) j * 2^j * 50 * (factor/(j+1)) + weighted vs (j+1)
def prefixNum := weighted (histogram 21) 0
def prefixDen := 256^21 * factor * words

theorem countPrefixes :
    (histogram 21).length = 22 ∧ (histogram 21).sum = 256^21 := by decide +kernel

theorem shortPrefix :
    1000000 * (cap/2) * prefixNum < 28213 * prefixDen := by decide +kernel

-- Each omitted expansion costs 1/words per candidate. The other terms
-- cover three early address guesses, the exceptional events and short reads.
theorem fourReads :
    10000 * ((3 * 2^(51-14) + 1)*prefixDen +
      (cap*(256^21 * factor) + (cap/2)*prefixNum) * 2^51) <
    284 * (2^51 * prefixDen) := by decide +kernel

theorem limitedResponse :
    10000 * (words + (cap + (cap/2)*2^119) * 2^51) < 3937 * (words * 2^51) := by decide +kernel

theorem fullSequence {total wins fail : Nat}
    (half : total ≤ 2*wins) (bound : 10000*fail < 284*total) :
    9432*wins < 10000*(wins-fail) := by omega

#print axioms sizes
#print axioms work
#print axioms rareKeys
#print axioms exception
#print axioms countPrefixes
#print axioms shortPrefix
#print axioms fourReads
#print axioms limitedResponse
#print axioms fullSequence
end LatticePost.Logged
