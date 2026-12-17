import BaselineRelations

/-! A public byte game with independent private coins. No LatticePost
    strategy, signing frame, history, secret or auxiliary sample index
    occurs in the type of the ordinary player. Aux denotes read-only
    ideal functions. An implementation must enforce and price that access. -/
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

inductive Initialize (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] : Type 1
  | abort
  | draw {B : Type} {l : Nat} (bs : Space B l) (next : B → Initialize b R)
  | launch (u : I → R) (norm : energy (coords b) u = 1) (tree : Client b R Packet)

abbrev PublicPlayer (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] :=
  List Byte → Matrix → Aux → Initialize b R

/-- The verifier gets the actual setup tables and the original oracle.
    The player gets only the encoded key, its public expansion and the
    independent ideal functions. Its tree sees H only through reads. -/
def verifyRun (e : Aux) (roots : Roots) (pad : Pads) (rho : Seed)
    (a : Matrix) (pub : Ordinary.Public) : Initialize b R → R
  | .abort => 0
  | .draw bs next => avg bs.xs fun j => verifyRun e roots pad rho a pub (next j)
  | .launch u _ tree => avg tables.xs fun h =>
      let src := Wire.external e roots pad h
      QuantumForgery.eval (byteJudge src rho a pub) (Wire.rawH src) tree u

variable (coins : Space X m) (aux : X → Aux)

def ordinaryGame (p : PublicPlayer b R) : R :=
  generated fun world rho mat sk =>
    let a := mat rho
    let pub := publicKey sk a
    avg coins.xs fun x => avg pads.xs fun pad =>
      verifyRun (aux x) world.1 (routed pad mat world.2) rho a pub
        (p (Wire.publicBytes rho pub) a (aux x))

def rawGame (p : PublicPlayer b R) : R :=
  sampleRaw fun pad mat small root key =>
    let a := mat key.1
    let pub := publicKey (small key.2.1) a
    avg coins.xs fun x =>
      verifyRun (aux x) root pad key.1 a pub (p (Wire.publicBytes key.1 pub) a (aux x))

theorem rawOrdinary (p : PublicPlayer b R) :
    rawGame coins aux p = ordinaryGame coins aux p := by
  let test := fun (pad : Pads) (mat : PublicTable) (small : Shorts) =>
    avg seeds32.xs fun xi => avg rawRoots.xs fun root =>
      let key := Seeded.parse (root xi)
      let a := mat key.1
      let pub := publicKey (small key.2.1) a
      avg coins.xs fun x =>
        verifyRun (aux x) (fun i => Seeded.parse (root i)) pad key.1 a pub
          (p (Wire.publicBytes key.1 pub) a (aux x))
  refine Eq.trans (jointLaw test) ?_
  rw [ordinaryGame,← byteSetup]
  simp only [fromBytes,test,avgSwap coins.xs pads.xs,avgSwap matrices.xs pads.xs,
    avgSwap shorts.xs pads.xs,avgSwap rawRoots.xs pads.xs,avgSwap seeds32.xs pads.xs,
    avgSwap seeds32.xs matrices.xs,avgSwap rawRoots.xs matrices.xs,avgSwap shorts.xs matrices.xs,
    avgSwap seeds32.xs shorts.xs,avgSwap rawRoots.xs shorts.xs]

variable (g : Wire.Strategy b R r t)
def publicClient : PublicPlayer b R := fun pk a e =>
  match Wire.parseRole (false,pk) with
  | some (.keyHash rho pub) =>
    .draw pads fun pad => .draw privateTables fun refs => .draw Ordinary.coins fun v =>
      let col := Ordinary.liftKey pub v
      let d := digest e rho pub
      let inner := freeze refs.2 (lowerX e pad (put refs.1 rho a) (Wire.lowerProgram (g.search pk)))
      let tree := client a col (expansion e) d (QuantumForgery.forward a pub (expansion e) d) inner [] []
      .launch (g.initial pk) (g.norm pk) (sendBytes tree)
  | _ => .abort

theorem publicEq (x : X) (root : Roots) (actual : Pads) (rho : Seed)
    (a : Matrix) (pub : Ordinary.Public) :
    verifyRun (aux x) root actual rho a pub
      (publicClient g (Wire.publicBytes rho pub) a (aux x)) =
      avg pads.xs fun pad => avg privateTables.xs fun refs =>
        atPublic aux (RoundedBridge.publicReader aux g) (x,pad,rho,refs) a pub := by
  rw [publicClient,show Wire.parseRole (false,Wire.publicBytes rho pub) =
    some (.keyHash rho pub) from Wire.parseRender (.keyHash rho pub)]
  simp only [verifyRun,atPublic,RoundedBridge.publicReader,lift,FullColumn.compile,Ordinary.roundTrip,
    RoundedBridge.check,environment,wrap,build,Wire.compileWire]
  apply congrArg (avg pads.xs)
  funext pad
  apply congrArg (avg privateTables.xs)
  funext refs
  apply congrArg (avg Ordinary.coins.xs)
  funext v
  apply congrArg (avg tables.xs)
  funext h
  exact sameRunWith root actual (aux x) pad (put refs.1 rho a) refs.2 rho a
    (Ordinary.liftKey pub v) pub (g.search (Wire.publicBytes rho pub)) [] [] h _

theorem ordinaryEq :
    ordinaryGame coins aux (publicClient g) = Strong.ordinaryRate coins aux g := by
  rw [Strong.ordinaryRate,RoundedBridge.ordinaryEq,seededScore,ordinaryGame]
  apply congrArg generated
  funext world rho mat sk
  simp only [publicEq,avgConst _ posPads,decoded,fromKey]

#print axioms rawOrdinary
#print axioms publicEq
#print axioms ordinaryEq
end
end LatticePost.Baseline
