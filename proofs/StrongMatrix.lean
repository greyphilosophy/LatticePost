import StrongGame

/-! The short-relation client receives one uniform public matrix. All the
    other tables, the signing key and the trial randomness are internal.
    Condition the raw streams consistently, even at the public seed. -/
namespace LatticePost.Strong
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

open ClassicalStep Wire
abbrev Experiment (R : Type) := Pads → PublicTable → Shorts → Roots → RootValue → R

def withMatrix (test : Experiment R) (a : Matrix) :=
  avg pads.xs fun z => avg matrices.xs fun mat => avg shorts.xs fun small =>
    avg seeds32.xs fun xi => avg rawRoots.xs fun root =>
      let key := Seeded.parse (root xi)
      let table := put mat key.1 a
      test (routed z table small) table small (fun i => Seeded.parse (root i)) key

theorem matrixLaw (test : Experiment R) :
    sampleRaw test = avg setups.xs (withMatrix test) := by
  let draw := fun (z : Pads) (mat : PublicTable) (small : Shorts) =>
    avg seeds32.xs fun xi => avg rawRoots.xs fun root =>
      test z mat small (fun i => Seeded.parse (root i)) (Seeded.parse (root xi))
  refine Eq.trans (jointLaw draw) ?_
  unfold withMatrix
  simp only [draw,avgSwap setups.xs pads.xs,avgSwap setups.xs matrices.xs,
    avgSwap setups.xs shorts.xs,avgSwap setups.xs seeds32.xs,avgSwap setups.xs rawRoots.xs,
    avgSwap matrices.xs shorts.xs,avgSwap matrices.xs seeds32.xs,avgSwap matrices.xs rawRoots.xs]
  apply congrArg (avg pads.xs)
  funext z
  apply congrArg (avg shorts.xs)
  funext small
  apply congrArg (avg seeds32.xs)
  funext xi
  apply congrArg (avg rawRoots.xs)
  funext root
  exact expose matrices setups setupCount (Seeded.parse (root xi)).1
    (fun mat _ => test (routed z mat small) mat small (fun i => Seeded.parse (root i))
      (Seeded.parse (root xi)))

theorem inputAt (mat : PublicTable) (key : RootValue) (a : Matrix) :
    put mat key.1 a key.1 = a := by simp [put]

variable (coins : Space X m) (aux : X → Aux) (g : Wire.Strategy b R r t)

abbrev Verdict := Matrix → Seed → Ordinary.Public → Source → Judge

def trialGame (e : Aux) (judge : Verdict) : Experiment R := fun pad mat small root key =>
  let sk := small key.2.1
  let a := mat key.1
  let pub := publicKey sk a
  let pk := publicBytes key.1 pub
  killed (ready pad key) (avg tables.xs fun h =>
    let src := external e root pad h
    run a key.1 sk src (judge a key.1 pub src) (g.search pk) [] (g.initial pk))

def relationTest : Verdict := fun a _ pub src => relationJudge a src pub

def success := avg coins.xs fun x => sampleRaw (trialGame g (aux x) fresh)

def onMatrix (a : Matrix) :=
  avg coins.xs fun x => withMatrix (trialGame g (aux x) relationTest) a

def sis := avg setups.xs (onMatrix coins aux g)

theorem comparison :
    success coins aux g ≤ QuantumTarget.wireSuccess coins aux g + sis coins aux g := by
  have eq : sis coins aux g = avg coins.xs (fun x =>
      sampleRaw (trialGame g (aux x) relationTest)) := by
    unfold sis onMatrix
    rw [avgSwap]
    simp only [matrixLaw]
  rw [eq,success,QuantumTarget.wireSuccess,← avgAdd]
  refine avgLe _ fun x => ?_
  simp only [Wire.success,trialGame,sampleRaw,← avgAdd]
  refine avgLe _ fun pad => avgLe _ fun mat => avgLe _ fun small =>
    avgLe _ fun xi => avgLe _ fun root => killSum _ ?_
  rw [← avgAdd]
  refine avgLe _ fun h => ?_
  exact divide _ _ _ _ _ [] _ (by intro pair mem; cases mem)

#print axioms inputAt
#print axioms matrixLaw
#print axioms comparison
end
end LatticePost.Strong
