import Finite44
import Cost44

/-! Only the selected profile needs random offsets. Replace the ideal
    bundle draw by a finite, uniform word tape for the simulated client.
    Charge exhaustion over every adaptive path, including measurements. -/
namespace LatticePost.Sign44.Security
open Lean.Grind PointMass Classical Hidden Coherent
open Adaptive (avg avgAdd avgSub avgConst avgLe avgSwap avgMul)
noncomputable section
set_option exponentiation.threshold 48000
attribute [local instance] Semiring.natCast
variable {R I : Type} {n : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}


def eps (k : Nat) : R := (Nat.cast (2^k : Nat) : R)⁻¹
theorem epsPos (k : Nat) : 0 ≤ eps (R := R) k := @Adaptive.Fractions.pos R _ _ (by infer_instance) Adaptive.fieldFractions (2^k)

theorem evalCap (judge : Judge) (base : Oracle) (c : Client b R) (u : I → R) :
    eval judge base c u ≤ energy (coords b) u := by
  induction c generalizing u with
  | stop => exact positiveEnergy b u
  | send past e =>
    rw [eval,value]
    split
    · exact Preorder.le_refl _
    · exact positiveEnergy b u
  | read r next ih =>
    rw [eval]
    have h := ih ((Coherent.gate r base).act u)
    rw [Gate.preserve] at h
    exact h
  | see bs lab next ih =>
    rw [eval]
    have h := sumLe bs.xs (fun j => ih j (part lab j u))
    unfold part at h
    rw [Hidden.partition] at h
    exact h
  | draw next ih =>
    rw [eval]
    have h := avgLe bundles.xs fun z => avgLe seeds.xs fun v => ih z v u
    simp only [avgConst _ seedCount,avgConst _ nonempty] at h
    exact h

theorem withFee {X : Type} (xs : List X) (pos : 0 < xs.length)
    {f g : X → R} {fee : R} (le : ∀ x, f x ≤ g x + fee) :
    avg xs f ≤ avg xs g + fee := by
  have h := avgLe xs le
  rw [avgAdd,avgConst _ pos] at h
  exact h

theorem avgCap {X : Type} (xs : List X) (pos : 0 < xs.length)
    {f : X → R} {bound : R} (le : ∀ x, f x ≤ bound) : avg xs f ≤ bound := by
  have h := avgLe xs le
  rw [avgConst _ pos] at h
  exact h

theorem avgNonneg {X : Type} (xs : List X) {f : X → R}
    (le : ∀ x, 0 ≤ f x) : 0 ≤ avg xs f := by
  have h := avgLe xs le
  rw [Adaptive.avgZero] at h
  exact h

/-- Generic cost of discarding a bad tape before a bounded experiment.
    The ideal score may already include a cost for the remaining steps. -/
theorem discard {X : Type} (xs : List X) (pos : 0 < xs.length) (good : X → Prop)
    (miss : X → Nat) (full : ∀ x, miss x = 1 ↔ ¬good x)
    {p E a y rest : R} (ep : 0 ≤ E) (rp : 0 ≤ rest)
    (tail : (avg xs fun x => (Nat.cast (miss x) : R)) ≤ p)
    (cap : a ≤ E) (old : a ≤ y + rest) :
    a ≤ (avg xs fun x => if good x then y else 0) + (rest + p*E) := by
  have h := withFee xs pos (f := fun _ => a)
    (g := fun x => (if good x then y else 0) + E * Nat.cast (miss x)) (fee := rest)
    (by
      intro x
      dsimp only
      split
      · have nz := OrderedRing.mul_nonneg ep (natPos (R := R) (miss x))
        grind
      · rename_i bad
        rw [(full x).mpr bad,Semiring.natCast_one,Semiring.mul_one]
        grind)
  rw [avgConst _ pos,avgAdd,avgMul] at h
  have h' := OrderedRing.mul_le_mul_of_nonneg_left tail ep
  grind

variable (ctx : Context) (t : Full) (judge : Judge) (base : Oracle)

def picked (i : Profile) (x : Mask (source i)) :=
  ClassicalGame.replaceAt (B := fun j => Mask (source j)) zerosBundle i x

theorem onlyOne (m : Payload) (z : Bundle) (v : Seeds) :
    propose ctx t m (picked m.idx (z m.idx)) v = propose ctx t m z v := by
  simp only [propose,askFor,request,picked,ClassicalGame.replaceAt,↓reduceDIte]

def wordPlay : Search b R → Log → (I → R) → R
  | .stop, _, _ => 0
  | .submit e, past, u => value (judge past e base) (energy (coords b) u)
  | .read r next, past, u => wordPlay next past ((Coherent.gate (route ctx past r) base).act u)
  | .see bs lab next, past, u => sum bs.xs fun j => wordPlay (next j) past (part lab j u)
  | .attempt m next, past, u =>
    avg maskTapes.xs fun x =>
      ((sampleWords m.idx x).map fun k =>
        avg seeds.xs fun v =>
          let o := (propose ctx t m (picked m.idx k) v).map Prod.snd
          wordPlay (next o) (record past m o) u).getD 0

def fee (n : Nat) (E : R) := (eps 416 * Nat.cast n) * E

theorem slotLaw (i : Profile) (test : Mask (source i) → R) :
    (avg maskTapes.xs fun x => ((sampleWords i x).map test).getD 0) =
    (avg maskTapes.xs fun x => if Stream.enough (maskWord i) 1024 x then
      avg bundles.xs (fun d => test (d i)) else 0) := by
  rw [tradeLaw i (fun o => (o.map test).getD 0)]
  apply congrArg (avg maskTapes.xs)
  funext x
  split <;> simp_all only [Option.map_some,Option.map_none,
    Option.getD_some,Option.getD_none,Adaptive.avgZero]

theorem feePos (k : Nat) {E : R} (he : 0 ≤ E) : 0 ≤ fee k E :=
  OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (epsPos _) (natPos _)) he

omit [LinearOrder R] [OrderedRing R] in
private theorem feeStep {k : Nat} (pos : 0 < k) (E : R) :
    fee (k-1) E + eps 416 * E = fee k E := by
  cases k with
  | zero => contradiction
  | succ k => rw [fee,fee,Nat.succ_sub_one,Semiring.natCast_succ]; grind

theorem wordBound (tree : Search b R) (past : Log) (u : I → R)
    {q k : Nat} (fit : Within q k tree) :
    eval judge base (client ctx t tree past) u ≤
      wordPlay ctx t judge base tree past u + fee k (energy (coords b) u) := by
  induction tree generalizing past u q k with
  | stop =>
    rw [client,eval,wordPlay,Semiring.add_comm,Semiring.add_zero]
    exact feePos _ (positiveEnergy b _)
  | submit e =>
    rw [client,eval,wordPlay]
    have h := feePos k (positiveEnergy b u)
    grind -cutsat
  | read r next ih =>
    rw [Within] at fit
    rw [client,eval,wordPlay]
    have h := ih past ((Coherent.gate (route ctx past r) base).act u) fit.2
    rw [Gate.preserve] at h
    exact h
  | see bs lab next ih =>
    rw [Within] at fit
    rw [client,eval,wordPlay]
    have h := sumLe bs.xs fun j => ih j past (part lab j u) (fit j)
    rw [sumAdd] at h
    simp only [fee,part,scalar,Hidden.partition] at h
    exact h
  | attempt m next ih =>
    rw [Within] at fit
    rw [wordPlay,slotLaw]
    simp only [onlyOne]
    rw [← feeStep fit.1]
    apply discard maskTapes.xs maskPos (fun x => Stream.enough (maskWord m.idx) 1024 x)
      _ (Stream.fails_iff _ _) (positiveEnergy b u) (feePos _ (positiveEnergy b u)) (maskTail m.idx)
      (evalCap judge base _ _)
    rw [client,eval]
    apply withFee _ nonempty
    intro d
    apply withFee _ seedCount
    intro v
    exact ih _ _ _ (fit.2 _)

def wordScore (plan : Plan b R) (a : Matrix) (col : Full) (check : Context → Judge) :=
  let p := compress col
  let c := plan.ctx a p
  avg tables.xs fun h =>
    wordPlay c col (check c) h (plan.strategy a p) [] (plan.start a p)

theorem wordScoreBound (plan : Plan b R) (a : Matrix) (col : Full) (check : Context → Judge) :
    score plan a col check ≤ wordScore plan a col check + fee (2^128) 1 := by
  apply withFee _ oracleCount
  intro h
  have le := wordBound (plan.ctx a (compress col)) col (check (plan.ctx a (compress col)))
    h _ [] (plan.start a (compress col)) (plan.fit a (compress col))
  rw [plan.norm] at le
  exact le

#print axioms evalCap
#print axioms discard
#print axioms slotLaw
#print axioms wordBound
#print axioms wordScoreBound
end
end LatticePost.Sign44.Security
