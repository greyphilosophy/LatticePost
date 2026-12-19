import Client44
import RoundLift

/-! Rounded-key strong comparison. The private column resampling is
    valid in a *uniform* comparison game, not assumed for real keys. -/
namespace LatticePost.Sign44.Security
open Lean.Grind PointMass Classical Hidden Coherent
open Adaptive (avg avgAdd avgSub avgConst avgLe avgSwap avgMul)
noncomputable section
set_option exponentiation.threshold 48000
attribute [local instance] Semiring.natCast
variable {R I : Type} {n : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

abbrev SecretTape := Tuple 2048 5
def shortKeys := tuples 2048 5

def fromTape (x : SecretTape) : Secrets where
  s1 c i := (x ⟨256*c.val+i.val,by omega⟩).val - (2 : Int)
  s2 r i := (x ⟨1024+256*r.val+i.val,by omega⟩).val - (2 : Int)
  first c i := by dsimp only; omega
  second r i := by dsimp only; omega

theorem keyCount : 0 < shortKeys.xs.length := by
  rw [shortKeys.size]; exact Nat.pow_pos (by decide)

abbrev ColumnTape := Tuple 1024 8380417
abbrev Coins := Tuple 1024 33562624
def columns := tuples 1024 8380417
def coins := tuples 1024 33562624
def unflatten (x : ColumnTape) : Full := fun r i => (x (output r i)).val

def round (t : ColumnTape) : Public := fun i => Ordinary.bucket (t i)
def fill (p : Public) (v : Coins) : ColumnTape := fun i => Ordinary.fill (p i) (v i)

theorem publicRound (t : ColumnTape) : compress (unflatten t) = round t := by
  funext j
  let r : Row := ⟨j.val/256,by omega⟩
  let i : Transform.Index := ⟨j.val%256,by omega⟩
  have eq : output r i = j := Fin.ext (Nat.div_add_mod _ _)
  have same : flatten (unflatten t) j = (t j).val := by
    change ((t (output r i)).val : Int) = _
    rw [eq]
  apply Fin.ext
  simp only [compress,same,round,Ordinary.bucket,Fin.ofNat]
  omega

theorem fillRound (p : Public) (v : Coins) : compress (unflatten (fill p v)) = p := by
  rw [publicRound]
  exact funext fun i => Ordinary.bucketFill _ _

def swap (x : ColumnTape × Coins) : ColumnTape × Coins :=
  (fill (round x.1) x.2,fun i => Ordinary.back (x.1 i) (x.2 i))

theorem twice (x : ColumnTape × Coins) : swap (swap x) = x :=
  Prod.ext (funext fun i => (Ordinary.exchange (x.1 i) (x.2 i)).1)
    (funext fun i => (Ordinary.exchange (x.1 i) (x.2 i)).2)

theorem coinCount : 0 < coins.xs.length := by
  rw [coins.size]; exact Nat.pow_pos (by decide)

abbrev Trial (R : Type) := Matrix → Full → R

def structured (test : Trial R) :=
  avg shortKeys.xs fun x => avg setups.xs fun a => test a (relation a (fromTape x))
def uniform (test : Trial R) :=
  avg setups.xs fun a => avg columns.xs fun t => test a (unflatten t)
def resample (test : Trial R) (a : Matrix) (p : Public) :=
  avg coins.xs fun v => test a (unflatten (fill p v))
def rounded (test : Trial R) : Trial R := fun a t => resample test a (compress t)

theorem uniformEq (test : Trial R) : uniform (rounded test) = uniform test := by
  unfold uniform
  apply congrArg (avg setups.xs)
  funext a
  have h := Adaptive.rearrange columns coins (fun x => test a (unflatten x.1)) swap swap twice twice
  simp only [swap,avgConst _ coinCount] at h
  simp only [rounded,resample,publicRound]
  exact h

def delta (test : Trial R) := structured test - uniform test
def advantage (test : Trial R) := if 0 ≤ delta test then delta test else -delta test

theorem roundTransfer (test : Trial R) :
    structured test ≤ structured (rounded test) + advantage test + advantage (rounded test) := by
  unfold advantage delta
  rw [uniformEq]
  split <;> split <;> grind

variable (plan : Plan b R)

def success : R :=
  avg shortKeys.xs fun x => avg setups.xs (actualAt plan (fromTape x))

def original : Trial R := fun a t => score plan a t plain
def collisionRisk : R := structured fun a t => score plan a t digestEvent
def matrixRisk : R := structured fun a t => score plan a t matrixEvent

/-- The only key input to this ordinary reader is the expanded matrix
    and the rounded public column. It has no signing oracle. -/
def publicAt (a : Matrix) (p : Public) :=
  avg coins.xs fun v =>
    let ctx := plan.ctx a p
    atClient ctx (unflatten (fill p v)) (plan.strategy a p) (plan.start a p) (plain ctx)

theorem publicEq (a : Matrix) (p : Public) :
    resample (original plan) a p = publicAt plan a p := by
  simp only [resample,original,score,fillRound,publicAt]

def ordinaryRisk : R :=
  avg shortKeys.xs fun x => avg setups.xs fun a =>
    publicAt plan a (compress (relation a (fromTape x)))

theorem roundedEq : structured (rounded (original plan)) = ordinaryRisk plan := by
  simp only [structured,rounded,publicEq,ordinaryRisk]

theorem idealBound :
    structured (idealAt plan) ≤ structured (original plan) + collisionRisk plan + matrixRisk plan := by
  unfold collisionRisk matrixRisk structured original
  rw [← avgAdd,← avgAdd]
  apply avgLe; intro x
  rw [← avgAdd,← avgAdd]
  exact avgLe _ fun a => scoreBound plan a _ (honestRange a (fromTape x))

theorem simulationBound :
    success plan - structured (idealAt plan) ≤ (Nat.cast (2^880 : Nat) : R)⁻¹ := by
  have h := avgLe shortKeys.xs (fun x => replacement plan (fromTape x))
  rw [avgSub,avgConst _ keyCount] at h
  exact h

private theorem combine {u a y o d e c m loss : R} (one : u - a ≤ loss)
    (two : a ≤ y + c + m) (three : y ≤ o + d + e) : u ≤ o + d + e + c + m + loss := by
  grind

/-- Strong event comparison with adaptive classical signing attempts
    and coherent challenge reads, including final verification. -/
theorem strongComparison :
    success plan ≤ ordinaryRisk plan + advantage (original plan) +
      advantage (rounded (original plan)) + collisionRisk plan + matrixRisk plan +
      (Nat.cast (2^880 : Nat) : R)⁻¹ := by
  have step := roundTransfer (original plan)
  rw [roundedEq] at step
  have first := simulationBound plan
  have second := idealBound plan
  exact combine first second step

#print axioms publicRound
#print axioms fillRound
#print axioms uniformEq
#print axioms roundTransfer
#print axioms roundedEq
#print axioms strongComparison
end
end LatticePost.Sign44.Security
