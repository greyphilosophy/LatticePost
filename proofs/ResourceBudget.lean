import ResourceViews

/-! Concrete work and storage schedules. These are upper budgets for
    reductions at named prices. No lower bound on solving an unrestricted
    lattice problem is used here. -/
namespace LatticePost.Resources
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X O : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

inductive Layout where
  | scan
  | trie
  deriving DecidableEq

inductive Job where
  | decision
  | target
  deriving DecidableEq

def keyBits := 832*8
def seedBits := 48*8
def matchCost := 2*keyBits + 2*(keyBits-1)
def sweepCost := 2*(matchCost + 3*seedBits + seedBits)
def trieReads := 2*(832+4)
def trieLogic := 2*3*seedBits

/-- Separate the adversary's own work from the startup cost. One raw
    charge covers both fixed setup operations and the challenge wrapper,
    excluding the private history. -/
structure Rates where
  startup : Nat
  raw : Nat
  trial : Nat
  gate : Nat
  memoryRead : Nat
  word : Nat
  decisionFinal : Nat
  targetFinal : Nat

def lookupCost (c : Rates) (layout : Layout) (t : Nat) :=
  match layout with
  | .scan => t * sweepCost * c.gate
  | .trie => trieReads * c.memoryRead + trieLogic * c.gate

def prices (c : Rates) (layout : Layout) (job : Job) (t : Nat) : Prices where
  outside := c.raw + lookupCost c layout t
  attempt := c.trial + (if layout = .trie then 2^20 else 0) * c.word
  finish := match job with
    | .decision => c.decisionFinal + t*1024*c.word
    | .target => c.targetFinal + t*(if layout = .trie then 32 else 256)*c.word

def work (c : Rates) (layout : Layout) (job : Job) (w r t : Nat) :=
  w + c.startup + allowance (prices c layout job t) r t

def records (layout : Layout) (t : Nat) :=
  match layout with
  | .scan => t*(keyBits + seedBits)
  | .trie => (1+833*t)*256*128

def storedBits (layout : Layout) (job : Job) (t : Nat) :=
  records layout t + t * (if job = .decision then 91*128 else 512)

def lookupScratch (layout : Layout) (t : Nat) :=
  match layout with
  | .scan => keyBits-1 + seedBits*t
  | .trie => (832+4)*128

/-- Rates for one sensitivity calculation in the ideal-access model.
    The rates themselves are explicit engineering hypotheses. -/
def exampleRates : Rates := ⟨2^26,2^22,2^26,1,1,1,2^26,2^27⟩

theorem counts :
    sweepCost = 56316 ∧ trieReads = 1672 ∧ trieLogic = 2304 ∧
    lookupScratch .trie 0 = 107008 ∧
    (1+833*2^104)*256 < 2^128 ∧
    833*(3*256+64) ≤ 2^20 := by decide +kernel

/-- Round up only once, after adding the workload and all prices. -/
def between (x k : Nat) := 2^(k-1) ≤ x ∧ x < 2^k

def sample (l : Layout) (j : Job) (e : Nat) :=
  work exampleRates l j (2^128) (2^e) (2^104)

theorem numeric (j : Job) :
    between (sample .scan j 59) 179 ∧ between (sample .trie j 59) 131 ∧
    between (sample .scan j 123) 243 ∧ between (sample .trie j 123) 146 ∧
    between (storedBits .trie j (2^104)) 129 ∧
    between (lookupScratch .scan (2^104)) 113 := by unfold between; cases j <;> decide +kernel

/-- Thresholds for a hypothetical score at most work / 2^k.
    The last two inequalities are strict at the constant-success cutoff. -/
theorem ratesNeeded (j : Job) :
    sample .scan .decision 59 * 2^130 ≤ 2^309 ∧
    sample .scan .target 59 * 2^129 ≤ 2^308 ∧
    sample .trie .decision 59 * 2^130 ≤ 2^261 ∧
    sample .trie .target 59 * 2^129 ≤ 2^260 ∧
    32 * sample .scan j 123 < 7*2^245 ∧ 32 * sample .trie j 123 < 7*2^148 := by
  cases j <;> decide +kernel

variable (c : Rates) (layout : Layout) (w : Nat)
variable (aux : X → Aux) (g : Wire.Strategy b R r t)

/-- Apply the actual prices separately for each endpoint, including
    the charge for the final freshness test and (where needed) overrides. -/
def Covers (j : Job) (budget : Nat) :=
  ∀ (z : X × Pads × Context) (a : Matrix) (col : Relation),
    let game := environment aux (Wire.compileWire g) z
    let p := prices c layout j t
    ∃ credit, w + c.startup + credit ≤ budget ∧
      match j with
      | .decision => Funded p t credit (decisionClient game a col)
      | .target => Funded p t credit (QuantumTarget.reader game a col)

theorem covers (j : Job) : Covers c layout w aux g j (work c layout j w r t) := by
  intro z a col
  refine ⟨allowance (prices c layout j t) r t,Nat.le_refl _,?_⟩
  cases j with
  | decision => exact (bothClients _ aux g z a col).1
  | target => exact (bothClients _ aux g z a col).2

open QuantumTarget
variable (coins : Space X m)

theorem transfer (pos : 0 < coins.xs.length) (hr : r ≤ 2^123) (ht : t ≤ 2^104)
    (win : 1 ≤ 2 * wireSuccess coins aux g)
    (collision : 32 * digestPairs coins aux (Wire.compileWire g) ≤ 1) :
    (Covers c layout w aux g .decision (work c layout .decision w r t) ∧
      7 ≤ 32 * decisionGap coins aux g) ∨
    (Covers c layout w aux g .target (work c layout .target w r t) ∧
      7 ≤ 32 * targetScore coins aux g) := by
  rcases QuantumTarget.halfSuccess coins aux g pos hr ht win collision with h|h
  · exact Or.inr ⟨covers _ _ _ _ _ _,h⟩
  · exact Or.inl ⟨covers _ _ _ _ _ _,h⟩

#print axioms counts
#print axioms numeric
#print axioms ratesNeeded
#print axioms covers
#print axioms transfer
end
end LatticePost.Resources
