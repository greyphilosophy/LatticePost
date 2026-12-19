import RetryLaw
import IdealFork

/-! Integer certificates for the expanded-key completion calculation.
    WordCounts connects the inclusion-exclusion terms to word totals.
    All divisions below are integer divisions. -/
namespace LatticePost.Completion
open PointMass
set_option exponentiation.threshold 70000
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

abbrev binomial := Fork.Ideal.fast

/-- Inclusion-exclusion terms for tau independent words in [0,8192).
    The extra dimension is slack in the integrated CDF. -/
def alternating (tau dim cap : Nat) : Nat → Int
  | 0 => binomial (cap + dim) dim
  | j+1 =>
    let a : Int := binomial tau (j+1) * binomial (cap-8192*(j+1)+dim) dim
    alternating tau dim cap j + if j%2 = 0 then -a else a

def boxes (tau dim cap : Nat) := alternating tau dim cap (cap/8192)

def moment (tau : Nat) : Int :=
  tau * (8192 : Int)^tau + 4*boxes tau (tau+1) (4095*tau-1)

theorem mean44 : 0 < moment 39 ∧ moment 39 < 2*11799*8192^39 := by decide +kernel
theorem mean65 : 0 < moment 49 ∧ moment 49 < 2*13222*8192^49 := by decide +kernel

theorem tail44 :
    0 ≤ boxes 39 39 (39*4096-95232) ∧
    10^11*2*boxes 39 39 (39*4096-95232) < 8192^39 := by decide +kernel
theorem tail65 : 49 * 4096 < 261888 := by decide

def q : Nat := 8380417
theorem splits : q = 1023 * 8192 + 1 ∧ q = 44*190464+1 ∧ q = 16*523776+1 :=
  by decide

theorem widths :
    (∀ i, 511 ≤ Codec44.width i) ∧ (∀ i, 2047 ≤ Wide.width i) := by decide +kernel

/-- The two per-root exception bounds combined, uniformly in profile. -/
def rankCost (eta cols width : Nat) : Prop :=
  1000*256*(width^(cols-1)+(2*eta+1)^(2*cols)) <
    width^(cols-1)*(2*eta+1)^(2*cols)
instance (eta cols width : Nat) : Decidable (rankCost eta cols width) := by
  unfold rankCost; infer_instance

theorem rank44 : rankCost 2 4 511 := by decide +kernel
theorem rank65 : rankCost 4 5 2047 := by decide +kernel

/-- Drop the exceptional residue of t, then keep strict low parts of r.
    These are counts in the independent uniform pair experiment. -/
def cells (rows m g b : Nat) := ((q-1) * (m * (2*(g-b)-1)))^(256*rows)

theorem cells44 : 429 * q^(2*1024) < 1000 * cells 4 44 95232 78 := by decide +kernel
theorem cells65 : 315 * q^(2*1536) < 1000 * cells 6 16 261888 196 := by decide +kernel

/-- For a list of equally likely outcomes, charge an adjustment failure
    once and a hint overflow at least h units of weight. -/
theorem postcheck {X : Type} (xs : List X) (bad : X → Bool) (weight : X → Nat)
    (h : Nat) :
    xs.length * h ≤ total xs (fun x =>
      bit (bad x = false ∧ weight x < h)) * h +
      total xs (fun x => bit (bad x = true)) * h + total xs weight := by
  rw [← constant,scale,scale,← plus,← plus]
  apply monotone
  intro x
  cases e : bad x <;> by_cases k : weight x < h <;> simp [k,bit] <;> omega

/-- Check the lower bound after allowing 1/1000 rank loss, the cell
    fraction, the adjustment tail and the first-moment hint penalty. -/
def margin (N cell low mean h tail : Nat) : Prop :=
  let den := 10^11*h*low
  let lost := N*tail*h*low + 10^11*N*mean
  90 * 1000 * den + 999 * cell * lost < 999 * cell * den

instance (a b c d e f : Nat) : Decidable (margin a b c d e f) := by
  unfold margin; infer_instance

theorem margin44 : margin 1024 429 190307 11799 81 1 := by decide +kernel
theorem margin65 : margin 1536 315 523383 13222 56 0 := by decide +kernel

#print axioms mean44
#print axioms mean65
#print axioms tail44
#print axioms widths
#print axioms rank44
#print axioms rank65
#print axioms cells44
#print axioms cells65
#print axioms postcheck
#print axioms margin44
#print axioms margin65
end LatticePost.Completion
