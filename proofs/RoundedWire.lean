import OrdinaryBytes

/-! Compile only the final output to an explicit message and signature.
    Intermediate measurements, reads, trial randomness and retry behavior
    are identical. Use the original challenge, never a private override,
    for ordinary byte verification. -/
namespace LatticePost.RoundedBridge
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open FullColumn

def sendBytes : Client b R Submission → Client b R Packet
  | .abort => .abort
  | .send o => .send (encode o)
  | .read r next => .read r (sendBytes next)
  | .see bs lab next => .see bs lab fun j => sendBytes (next j)
  | .sample next => .sample fun z v => sendBytes (next z v)

theorem preserve {q k : Nat} (tree : Client b R Submission) (fit : Limited q k tree) :
    Limited q k (sendBytes tree) := by
  induction tree generalizing q k with
  | abort => trivial
  | send o => exact fit
  | read op next ih => exact ⟨fit.1,ih fit.2⟩
  | see _ _ _ ih => exact fun i => ih i (fit i)
  | sample _ ih => exact ⟨fit.1,fun z v => ih z v (fit.2 z v)⟩

/-- The verifier may use its genuine setup tables independently of the
    private references used to run the strategy. -/
theorem sameRunWith (actualRoots : Roots) (actualPads : Pads)
    (e : Aux) (pad : Pads) (mat : PublicTable) (world : World)
    (rho : Seed) (a : Matrix) (col : Relation) (pub : Ordinary.Public)
    (tree : Wire.Program b R) (past : Issued Frame) (w : View) (h : Oracle) (u : I → R) :
    let d := digest e rho pub
    let inner := freeze world (lowerX e pad mat (Wire.lowerProgram tree))
    let c := client a col (expansion e) d (QuantumForgery.forward a pub (expansion e) d) inner past w
    let src := Wire.external e actualRoots actualPads h
    eval (byteJudge src rho a pub) (Wire.rawH src) (sendBytes c) u =
      eval (ordinary a pub (expansion e) d) h c u := by
  dsimp only
  rw [Wire.hashAgrees]
  induction tree generalizing past w u with
  | stop => rfl
  | submit m s => exact byteForward e actualRoots actualPads h rho a pub past w m s _
  | read op next ih =>
    simp only [Wire.lowerProgram,lowerX,freeze,client,sendBytes,QuantumForgery.eval]
    exact ih _ _ _
  | see bs lab next ih =>
    simp only [Wire.lowerProgram,lowerX,freeze,client,sendBytes,QuantumForgery.eval,ih]
  | attempt m next ih =>
    simp only [Wire.lowerProgram,lowerX,freeze,client,sendBytes,QuantumForgery.eval,ih]

theorem sameRun (e : Aux) (pad : Pads) (mat : PublicTable) (world : World)
    (rho : Seed) (a : Matrix) (col : Relation) (pub : Ordinary.Public)
    (tree : Wire.Program b R) (past : Issued Frame) (w : View) (h : Oracle) (u : I → R) :
    let d := digest e rho pub
    let inner := freeze world (lowerX e pad mat (Wire.lowerProgram tree))
    let c := client a col (expansion e) d (QuantumForgery.forward a pub (expansion e) d) inner past w
    let src := Wire.external e world.1 pad h
    eval (byteJudge src rho a pub) (Wire.rawH src) (sendBytes c) u =
      eval (ordinary a pub (expansion e) d) h c u :=
  sameRunWith world.1 pad e pad mat world rho a col pub tree past w h u

variable (coins : Space X m) (aux : X → Aux)

def atBytes (p : Reader b R X) (z : Settings X) (a : Matrix) (pub : Ordinary.Public) :=
  avg Ordinary.coins.xs fun v => avg tables.xs fun h =>
    let src := Wire.external (aux z.1) z.2.2.2.2.1 z.2.1 h
    eval (byteJudge src z.2.2.1 a pub) (Wire.rawH src) (sendBytes (p.tree z a pub v))
      (p.start z a pub v)

def readKey (p : Reader b R X) (mat : PublicTable) (pk : List Byte) : R :=
  match Wire.parseRole (false,pk) with
  | some (.keyHash rho pub) =>
    avg coins.xs fun x => avg pads.xs fun pad => avg privateTables.xs fun refs =>
      atBytes aux p (x,pad,rho,refs) (mat rho) pub
  | _ => 0

def ordinaryScore (p : Reader b R X) := generated fun _ rho mat sk =>
  readKey coins aux p mat (Wire.publicBytes rho (publicKey sk (mat rho)))

variable (g : Wire.Strategy b R r t)

def publicReader := lift (FullColumn.compile aux g)

theorem byteEq (z : Settings X) (a : Matrix) (pub : Ordinary.Public) :
    atBytes aux (publicReader aux g) z a pub =
    atPublic aux (publicReader aux g) z a pub := by
  apply congrArg (avg Ordinary.coins.xs)
  funext v
  apply congrArg (avg tables.xs)
  funext h
  simp only [publicReader,lift,FullColumn.compile,Ordinary.roundTrip,check,environment,
    wrap,build,Wire.compileWire]
  exact sameRun _ _ _ _ _ _ _ _ _ _ _ _ _

theorem ordinaryEq :
    ordinaryScore coins aux (publicReader aux g) = seededScore coins aux (publicReader aux g) := by
  have every (mat : PublicTable) (pk : List Byte) :
      readKey coins aux (publicReader aux g) mat pk =
      withBytes coins aux (publicReader aux g) mat pk := by
    simp only [readKey,withBytes,fromKey,byteEq]
    cases Wire.parseRole (false,pk) with
    | none => rfl
    | some k => cases k <;> rfl
  simp only [ordinaryScore,seededScore,every]

#print axioms preserve
#print axioms sameRunWith
#print axioms sameRun
#print axioms byteEq
#print axioms ordinaryEq
end
end LatticePost.RoundedBridge
