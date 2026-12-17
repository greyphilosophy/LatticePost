import BaselineOrdinary

/-! The ordinary read-only player can be scored conditional on successful
    bounded key setup. The exchange of accepted words preserves every
    success bit, including at the key selected by a hidden seed. -/
namespace LatticePost.Baseline
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open FullColumn

open RoundedBridge ClassicalStep
open scoped Classical
variable {d k w q : Nat} {Y : Type}

theorem lookupMean (ts : Space (X → Y) n) (ys : Space Y m)
    (nz : 0 < ts.xs.length) (pos : 0 < ys.xs.length) (i : X) (f : Y → R) :
    (avg ts.xs fun h => f (h i)) = avg ys.xs f := by
  rw [expose ts ys pos i (fun _ y => f y),avgConst _ nz]

private theorem countRead (c : Codec w q) (xs : List (Fin w)) :
    (xs.filterMap c.read).length = (xs.map fun x => (c.read x).isSome).count true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : c.read x <;> simp [e,ih]

theorem enoughSwap (c : Codec w q) (x : Tuple n w) (y : Tuple d q) :
    enough c k (swapDigits c x y).1 ↔ enough c k x := by
  simp only [enough,swapDigits,listTuple,Codec.perm,countRead,Codec.pattern]

theorem readyRoute (pad : Pads) (mat : PublicTable) (small : Shorts) (key : RootValue) :
    ready (routed pad mat small) key ↔ ready pad key := by
  simp only [ready,routed,patch,enoughSwap]

def completeSetup (a : MatrixTape) (s : ShortTape) :=
  (∀ i, enough matrixWord 256 (a i)) ∧ ∀ i, enough shortWord 256 (s i)

def good (R : Type) [Field R] [LinearOrder R] [OrderedRing R] : R :=
  avg matrixTapes.xs fun a => avg shortTapes.xs fun s => killed (completeSetup a s) (1:R)

theorem selected (key : RootValue) (v : R) :
    (avg pads.xs fun pad => killed (ready pad key) v) = good R * v := by
  rw [pads,productMean]
  have h (a : MatrixTape) : (avg shortPads.xs fun t =>
      killed (completeSetup a (t key.2.1)) v) =
      avg shortTapes.xs fun s => killed (completeSetup a s) v :=
    lookupMean shortPads shortTapes (tabPos _ _) (tabPos _ _) key.2.1 (fun s => killed (completeSetup a s) v)
  change (avg matrixPads.xs fun t => avg shortPads.xs fun u =>
    killed (completeSetup (t key.1) (u key.2.1)) v) = _
  simp only [h]
  rw [lookupMean matrixPads matrixTapes (tabPos _ _) (tabPos _ _) key.1
    (fun a => avg shortTapes.xs fun s => killed (completeSetup a s) v)]
  have mult (p : Prop) : killed p v = v * killed p 1 := by
    by_cases e : p <;> simp only [killed,e,if_true,if_false,Semiring.mul_one,Semiring.mul_zero]
  simp only [mult,avgMul,good]
  exact CommSemiring.mul_comm _ _

/-- The test can depend on the true key, the full public and secret
    tables and all private simulation randomness, but not the hidden
    pattern of accepted versus skipped setup words. -/
abbrev KeyTest (R : Type) := PublicTable → Shorts → Roots → RootValue → R

theorem conditioned (test : KeyTest R) :
    sampleRaw (fun pad mat small root key => killed (ready pad key) (test mat small root key)) =
    good R * sampleRaw (fun _ mat small root key => test mat small root key) := by
  let draw := fun (pad : Pads) (mat : PublicTable) (small : Shorts) =>
    avg seeds32.xs fun xi => avg rawRoots.xs fun root =>
      let key := Seeded.parse (root xi)
      killed (ready pad key) (test mat small (fun i => Seeded.parse (root i)) key)
  let all := fun (_ : Pads) (mat : PublicTable) (small : Shorts) =>
    avg seeds32.xs fun xi => avg rawRoots.xs fun root =>
      test mat small (fun i => Seeded.parse (root i)) (Seeded.parse (root xi))
  refine Eq.trans (jointLaw draw) ((Eq.trans ?_ (congrArg (good R * ·) (jointLaw all).symm)))
  simp only [draw,all,readyRoute,avgSwap pads.xs matrices.xs,avgSwap pads.xs shorts.xs,
    avgSwap pads.xs seeds32.xs,avgSwap pads.xs rawRoots.xs,selected,avgConst _ posPads,avgMul]

variable (coins : Space X m) (aux : X → Aux) (g : Wire.Strategy b R r t)

def boundedGame (p : PublicPlayer b R) : R :=
  sampleRaw fun pad mat small root key =>
    let a := mat key.1
    let pub := publicKey (small key.2.1) a
    killed (ready pad key) (avg coins.xs fun x =>
      verifyRun (aux x) root pad key.1 a pub (p (Wire.publicBytes key.1 pub) a (aux x)))

theorem jointSuccess :
    boundedGame coins aux (publicClient g) = good R * Strong.ordinaryRate coins aux g := by
  rw [← ordinaryEq,← rawOrdinary,rawGame,boundedGame]
  simp only [publicEq]
  exact conditioned (fun mat small _ key =>
    let a := mat key.1
    let pub := publicKey (small key.2.1) a
    avg coins.xs fun x => avg pads.xs fun pad => avg privateTables.xs fun refs =>
      atPublic aux (RoundedBridge.publicReader aux g) (x,pad,key.1,refs) a pub)

#print axioms enoughSwap
#print axioms readyRoute
#print axioms selected
#print axioms conditioned
#print axioms jointSuccess
end
end LatticePost.Baseline
