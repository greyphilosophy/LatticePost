import LiftWords44
import SeedEnergy

/-! A second form of the strong comparison. Each of the five scores uses
    finite binary tapes for the simulator's own draws and rounding lift.
    These costs exclude the experiment's input and base oracle. -/
namespace LatticePost.Sign44.Security
open Lean.Grind PointMass Classical Hidden Coherent
open Adaptive (avg avgAdd avgSub avgConst avgLe avgSwap avgMul)
noncomputable section
set_option exponentiation.threshold 48000
attribute [local instance] Semiring.natCast
variable {R I : Type} {n : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}


theorem wordCap (ctx : Context) (t : Full) (judge : Judge) (base : Oracle)
    (tree : Search b R) (past : Log) (u : I → R) :
    wordPlay ctx t judge base tree past u ≤ energy (coords b) u := by
  induction tree generalizing past u with
  | stop => exact positiveEnergy b u
  | submit e =>
    rw [wordPlay,value]
    split
    · exact Preorder.le_refl _
    · exact positiveEnergy b u
  | read r next ih =>
    rw [wordPlay]
    have h := ih past ((Coherent.gate (route ctx past r) base).act u)
    rw [Gate.preserve] at h
    exact h
  | see bs lab next ih =>
    rw [wordPlay]
    have h := sumLe bs.xs fun j => ih j past (part lab j u)
    unfold part at h
    rw [Hidden.partition] at h
    exact h
  | attempt m next ih =>
    rw [wordPlay]
    apply avgCap _ maskPos
    intro x
    cases sampleWords m.idx x with
    | none => exact positiveEnergy b u
    | some z =>
      rw [Option.map_some,Option.getD_some]
      apply avgCap _ seedCount
      exact fun _ => ih _ _ _

theorem columnCount : 0 < columns.xs.length := by
  rw [columns.size]; exact Nat.pow_pos (by decide)

theorem fairRound (test : Trial R) (cap : ∀ a t, test a t ≤ 1) :
    structured test ≤ structured (reround test) + advantage test +
      advantage (reround test) + eps 880 := by
  have bound : uniform (rounded test) ≤ uniform (reround test) + eps 880 := by
    apply withFee _ setupCount
    intro a
    apply withFee _ columnCount
    exact fun _ => sampledLift test cap a _
  rw [uniformEq] at bound
  unfold advantage delta
  split <;> split <;> grind

variable (plan : Plan b R)

def wordTest (check : Context → Judge) : Trial R := fun a t => wordScore plan a t check

theorem wordTestCap (check : Context → Judge) (a : Matrix) (t : Full) :
    wordTest plan check a t ≤ 1 := by
  have h := avgCap tables.xs oracleCount fun base =>
    wordCap (plan.ctx a (compress t)) t (check (plan.ctx a (compress t))) base
      (plan.strategy a (compress t)) [] (plan.start a (compress t))
  rw [plan.norm] at h
  exact h

theorem wordTestBound (check : Context → Judge) :
    structured (fun a t => score plan a t check) ≤
      structured (wordTest plan check) + fee (2^128) 1 := by
  apply withFee _ keyCount
  intro x
  apply withFee _ setupCount
  exact fun a => wordScoreBound plan a _ check

def ordinaryWords :=
  avg shortKeys.xs fun x => avg setups.xs fun a =>
    let p := compress (relation a (fromTape x))
    let ctx := plan.ctx a p
    avg tapes.xs fun tape =>
      ((liftDraw tape).map fun v =>
        avg tables.xs fun base =>
          wordPlay ctx (unflatten (fill p v)) (plain ctx) base (plan.strategy a p) []
            (plan.start a p)).getD 0

theorem publicWords : structured (reround (wordTest plan plain)) = ordinaryWords plan := by
  simp only [structured,reround,lifted,wordTest,wordScore,fillRound,ordinaryWords]

def charge : R := fee (2^128) (1 : R)

theorem epsScale {a b f : Nat} (h : f*2^b = 2^a) :
    eps (R := R) a * Nat.cast f = eps b := by
  have norm : eps (R := R) a * Nat.cast f * Nat.cast (2^b : Nat) = 1 := by
    rw [Semiring.mul_assoc,← Semiring.natCast_mul,h]
    exact Seeded.cancelInv _ (Nat.pow_pos (by decide))
  have inv : (Nat.cast (2^b : Nat) : R) * eps b = 1 := by
    rw [CommRing.mul_comm]; exact Seeded.cancelInv _ (Nat.pow_pos (by decide))
  have eq := congrArg (fun y : R => y * eps b) norm
  dsimp only at eq
  rw [Semiring.mul_assoc _ (Nat.cast (2^b : Nat)) _,inv,Semiring.mul_one,Semiring.one_mul] at eq
  exact eq

theorem charged : charge (R := R) = eps 288 := by
  rw [charge,fee,Semiring.mul_one]
  exact epsScale (by decide +kernel)

private theorem four {a b c : R} (le : a * 2 ≤ b) (eq : b * 4 = c) :
    a + a + b + b + b ≤ c := by grind

theorem loss : eps (R := R) 880 + eps 880 + eps 288 + eps 288 + eps 288 ≤ eps 286 := by
  have high : (2 : R) ≤ Nat.cast (2^592 : Nat) := by
    rw [Semiring.ofNat_eq_natCast 2]
    exact natLe (by decide +kernel)
  apply four
  · have le := OrderedRing.mul_le_mul_of_nonneg_left high (epsPos 880)
    rw [epsScale (b := 288) (by decide +kernel)] at le
    exact le
  · rw [Semiring.ofNat_eq_natCast 4]
    exact epsScale (by decide +kernel)

private theorem addScores {x y z p p' c c' m m' o d e f g h : R}
    (finite : x ≤ y) (replacement : y - z ≤ f)
    (split : z ≤ p + c + m) (first : p ≤ p' + g)
    (second : c ≤ c' + g) (third : m ≤ m' + g)
    (lift : p' ≤ o + d + e + f) (small : f+f+g+g+g ≤ h) :
    x ≤ o + d + e + c' + m' + h := by grind

/-- The simulated clients use only independent finite tapes in addition
    to experiment inputs and the read-only base oracle. The challenges
    in the search may still be queried coherently. -/
theorem wordComparison (expansion : Matrix → Public → Expansion)
    (ok : ∀ a p, agrees (expansion a p) (plan.expand a p)) :
    finiteSuccess plan expansion ≤ ordinaryWords plan +
      advantage (wordTest plan plain) + advantage (reround (wordTest plan plain)) +
      structured (wordTest plan digestEvent) + structured (wordTest plan matrixEvent) + eps 286 := by
  have lift := fairRound (wordTest plan plain) (wordTestCap plan plain)
  rw [publicWords] at lift
  refine addScores (finiteLe plan expansion ok) (simulationBound plan) (idealBound plan)
    (wordTestBound plan plain) (wordTestBound plan digestEvent) (wordTestBound plan matrixEvent)
    lift ?_
  change eps (R := R) 880 + eps 880 + charge + charge + charge ≤ eps 286
  rw [charged]
  exact loss

/-- One lift plus a mask and a 32-byte seed per requested trial.
    The base oracle and key generation are external to this accounting. -/
def randomBits (attempts : Nat) := 1280*32 + attempts*(1069*32+32*8)

theorem randomBudget {k : Nat} (fit : k ≤ 2^128) : randomBits k < 2^144 := by
  have le := Nat.mul_le_mul_right (1069*32+32*8) fit
  unfold randomBits
  omega

#print axioms wordCap
#print axioms fairRound
#print axioms publicWords
#print axioms charged
#print axioms loss
#print axioms wordComparison
#print axioms randomBudget
end
end LatticePost.Sign44.Security
