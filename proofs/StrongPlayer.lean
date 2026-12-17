import StrongPackets

/-! Give the extra premise an independent game. After setup there are
    only private draws, measurements, gates and a vector output. All
    private gates and draws must be realized within the stated prices. -/
namespace LatticePost.Strong
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

open ClassicalStep Wire
open scoped Classical

inductive Circuit (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] : Type 1
  | stop
  | send (z : Response) (u : Full)
  | gate (op : Gate (coords (R := R) b)) (next : Circuit b R)
  | see {B : Type} {l : Nat} (bs : Space B l) (lab : I → B) (next : B → Circuit b R)
  | draw {B : Type} {l : Nat} (bs : Space B l) (next : B → Circuit b R)

inductive Start (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] : Type 1
  | stop
  | draw {B : Type} {l : Nat} (bs : Space B l) (next : B → Start b R)
  | launch (v : I → R) (unit : energy (coords b) v = 1) (tree : Circuit b R)

abbrev MatrixPlayer (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] :=
  Matrix → Start b R

variable (a : Matrix)

def execute : Circuit b R → (I → R) → R
  | .stop, _ => 0
  | .send z u, v => killed (systematic a strongRadius z u) (energy (coords b) v)
  | .gate op next, v => execute next (op.act v)
  | .see bs lab next, v => sum bs.xs fun j => execute (next j) (part lab j v)
  | .draw bs next, v => avg bs.xs fun j => execute (next j) v

def beginRun : Start b R → R
  | .stop => 0
  | .draw bs next => avg bs.xs fun j => beginRun (next j)
  | .launch v _ tree => execute a tree v

def matrixScore (p : MatrixPlayer b R) := avg setups.xs fun mat => beginRun mat (p mat)

variable (rho : Seed) (sk : Witness) (src : Source)

def privateRun : Program b R → History → Circuit b R
  | .stop, _ => .stop
  | .submit msg s, past =>
    match offer a (publicKey sk a) src past msg s with
    | none => .stop
    | some z => .send z (completion a z)
  | .read op next, past =>
    .gate ((oracle b (lookup op (fun x => Stream.take (src x.1) x.2))).after op.mix)
      (privateRun next past)
  | .see bs lab next, past => .see bs lab fun j => privateRun (next j) past
  | .attempt msg next, past => .draw maskTapes fun x => .draw Wide.bundles fun z =>
      let d := (trade msg.idx (x,z)).2
      let m := attemptInput src (publicBytes rho (publicKey sk a)) msg
      let v := rawH src (Wide.point a m d)
      let out := (Wide.honest a (Recovery.secrets sk) (rawExpand src)).check m d v
      if enough (maskWord msg.idx) 1280 x ∧ rawBad src v = false then
        privateRun (next out) (logReply past msg out)
      else .stop

theorem privateEq (tree : Program b R) (past : History) (u : I → R) :
    execute a (privateRun a rho sk src tree past) u =
      run a rho sk src (relationJudge a src (publicKey sk a)) tree past u := by
  induction tree generalizing past u with
  | stop => rfl
  | submit msg s =>
    simp only [privateRun,run,relationJudge]
    cases offer a (publicKey sk a) src past msg s <;> simp [execute,accepts,killed]
  | read op next ih => exact ih _ _
  | see bs lab next ih =>
    simp only [privateRun,execute,run,ih]
  | attempt msg next ih =>
    simp only [privateRun,execute,run]
    apply congrArg (avg maskTapes.xs)
    funext x
    apply congrArg (avg Wide.bundles.xs)
    funext z
    rw [killed]
    split
    · exact ih _ _ _
    · rfl

variable (coins : Space X m) (aux : X → Aux) (g : Wire.Strategy b R r t)

def matrixClient : MatrixPlayer b R := fun mat =>
  .draw coins fun x => .draw pads fun z => .draw matrices fun table =>
  .draw shorts fun small => .draw seeds32 fun xi => .draw rawRoots fun root =>
    let key := Seeded.parse (root xi)
    let tab := put table key.1 mat
    let pad := routed z tab small
    let secret := small key.2.1
    let pk := publicBytes key.1 (publicKey secret mat)
    if ready pad key then .draw tables fun h =>
      let f := external (aux x) (fun i => Seeded.parse (root i)) pad h
      .launch (g.initial pk) (g.norm pk) (privateRun mat key.1 secret f (g.search pk) [])
    else .stop

theorem scoreEq :
    matrixScore (matrixClient coins aux g) = sis coins aux g := by
  unfold matrixScore sis
  apply congrArg (avg setups.xs)
  funext mat
  simp only [matrixClient,beginRun,onMatrix,withMatrix,trialGame,relationTest,inputAt]
  apply congrArg (avg coins.xs)
  funext x
  apply congrArg (avg pads.xs)
  funext z
  apply congrArg (avg matrices.xs)
  funext table
  apply congrArg (avg shorts.xs)
  funext small
  apply congrArg (avg seeds32.xs)
  funext xi
  apply congrArg (avg rawRoots.xs)
  funext root
  rw [killed]
  split
  · simp only [beginRun,privateEq]
  · rfl

#print axioms privateEq
#print axioms scoreEq
end
end LatticePost.Strong
