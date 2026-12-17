import WireOracle

/-! Raw queries and canonical payloads in the finite, fail-closed forgery game. -/
namespace LatticePost.Wire
open Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

inductive Program (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] : Type 1
  | stop
  | submit (msg : Payload) (s : Signature)
  | read (op : ByteRead b R) (next : Program b R)
  | see {B : Type} {l : Nat} (bs : Space B l) (lab : I → B) (next : B → Program b R)
  | attempt (msg : Payload) (next : Option Signature → Program b R)

def lowerProgram : Program b R → Stream.Script b R
  | .stop => .stop
  | .submit msg s => .submit (asFrame msg) s
  | .read op next => .read (adapt op) (lowerProgram next)
  | .see bs lab next => .see bs lab fun j => lowerProgram (next j)
  | .attempt msg next => .attempt (asFrame msg) fun v => lowerProgram (next v)

/-- Only outside calls and signing trials are counted here. Verification
    is charged by the compiler on every path that reaches a submission. -/
def WithinWire : Nat → Nat → Program b R → Prop
  | _, _, .stop => True
  | _, _, .submit _ _ => True
  | r, t, .read _ next => 0 < r ∧ WithinWire (r-1) t next
  | r, t, .see _ _ next => ∀ j, WithinWire r t (next j)
  | r, t, .attempt _ next => 0 < t ∧ ∀ o, WithinWire r (t-1) (next o)

variable {r t : Nat}

theorem fits (tree : Program b R) (cap : WithinWire r t tree) :
    FitsX (3*r+1) t (2*r) (lowerProgram tree) := by
  induction tree generalizing r t with
  | stop => trivial
  | submit _ _ => rw [lowerProgram,FitsX]; omega
  | read op next ih =>
    rw [WithinWire] at cap
    rw [lowerProgram,FitsX,show 3*r+1-3 = 3*(r-1)+1 by omega,show 2*r-2 = 2*(r-1) by omega]
    exact ⟨by omega,by omega,ih cap.2⟩
  | see _ _ _ ih => exact fun j => ih j (cap j)
  | attempt _ _ ih => exact ⟨cap.1,fun o => ih o (cap.2 o)⟩

structure Strategy (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R]
    (r t : Nat) where
  search : List Byte → Program b R
  initial : List Byte → I → R
  norm : ∀ pk, energy (coords b) (initial pk) = 1
  cap : ∀ pk, WithinWire r t (search pk)

def compileWire (g : Strategy b R r t) : Stream.Plan b R (3*r+1) t (2*r) where
  search rho pub := lowerProgram (g.search (publicBytes rho pub))
  initial rho pub := g.initial (publicBytes rho pub)
  norm _ _ := g.norm _
  cap _ _ := fits _ (g.cap _)

variable (a : Matrix) (rho : Seed) (pub : Ordinary.Public) (sk : Witness)
variable (f : Source)

theorem freshIff (past : List Payload) (msg : Payload) :
    asFrame msg ∉ past.map asFrame ↔ msg ∉ past := by
  rw [List.mem_map]
  exact ⟨fun h mem => h ⟨msg,mem,rfl⟩,fun h ⟨_,mem,eq⟩ => h (frameInj eq ▸ mem)⟩

def toFrames (past : Issued Payload) : Issued Frame :=
  past.map (fun old => (asFrame old.1,old.2))

theorem selectFrames (past : Issued Payload) (c : Digits) :
    atCommitment (toFrames past) c = (atCommitment past c).map asFrame := by
  induction past with
  | nil => rfl
  | cons e past ih =>
    unfold atCommitment toFrames at *
    by_cases eq : e.2 = c <;> simp [eq,ih]

theorem recordFrames (expander : Expand) (past : Issued Payload) (msg : Payload) (o : Option Signature) :
    toFrames (record a pub expander past msg o) =
      record a pub expander (toFrames past) (asFrame msg) o := by
  cases o <;> rfl

def wins (past : Issued Payload) (msg : Payload) (s : Signature) : Prop :=
  let mu := rawDigest f (publicBytes rho pub) msg
  let x := Ordinary.checkPoint a pub (rawExpand f) mu s
  msg ∉ atCommitment past x.2 ∧ inBox (Wide.width msg.idx) (lo (asFrame msg)) s.2.1 ∧
    Forgery.ResponseBound s.2.1 ∧ (digits 1536).xs.countP s.2.2 ≤ 55 ∧ s.1 = rawH f x

def attemptInput (pk : List Byte) (msg : Payload) : Wide.Msg :=
  ⟨msg.idx,lo (asFrame msg),rawDigest f pk msg⟩

def playBytes : Program b R → Issued Payload → (I → R) → R
  | .stop, _, _ => 0
  | .submit msg s, past, u => killed (wins a rho pub f past msg s) (energy (coords b) u)
  | .read op next, past, u => playBytes next past (rawStep op f u)
  | .see bs lab next, past, u => sum bs.xs fun j => playBytes (next j) past (part lab j u)
  | .attempt msg next, past, u => avg maskTapes.xs fun x => avg Wide.bundles.xs fun z =>
      let d := (trade msg.idx (x,z)).2
      let m := attemptInput f (publicBytes rho pub) msg
      let v := rawH f (Wide.point a m d)
      let rule := Wide.honest a (Recovery.secrets sk) (rawExpand f)
      killed (enough (maskWord msg.idx) 1280 x ∧ rawBad f v = false)
        (playBytes (next (rule.check m d v)) (record a pub (rawExpand f) past msg (rule.check m d v)) u)

variable (e : Aux) (root : Roots) (pad : Pads) (h : Oracle)
omit [LinearOrder R] [OrderedRing R] in
theorem winEq (past : Issued Payload) (msg : Payload) (s : Signature) (mass : R) :
    killed (wins a rho pub (external e root pad h) past msg s) mass =
      winValue (lpCheck a pub (expansion e) (digest e rho pub)
        (toFrames past) (asFrame msg) s) h mass := by
  simp only [killed,wins,digestAgrees,hashAgrees,expansionAgrees,winValue,lpCheck,
    decide_eq_true_eq,Wide.ForgeryGame.Win,selectFrames,freshIff]
  rfl

theorem inputEq (msg : Payload) :
    attemptInput (external e root pad h) (publicBytes rho pub) msg =
      request (digest e rho pub) (asFrame msg) := by
  rw [attemptInput,digestAgrees]; rfl

theorem playEq (mat : PublicTable) (tree : Program b R) (past : Issued Payload) (u : I → R) :
    playBytes (mat rho) rho pub sk (external e root pad h) tree past u =
    limited e pad mat root rho pub (Wide.honest (mat rho) (Recovery.secrets sk) (expansion e))
      (lowerProgram tree) (toFrames past) h u := by
  induction tree generalizing past u with
  | stop => rfl
  | submit msg s => exact winEq _ _ _ _ _ _ _ _ _ _ _
  | read op next ih => rw [playBytes,lowerProgram,limited,ih]; rfl
  | see bs lab next ih => simp only [playBytes,lowerProgram,limited,ih]
  | attempt msg next ih =>
    simp only [playBytes,lowerProgram,limited,inputEq,badAgrees,hashAgrees,expansionAgrees,ih,
      recordFrames,trial]
    rfl

#print axioms fits
#print axioms freshIff
#print axioms selectFrames
#print axioms recordFrames
#print axioms winEq
#print axioms inputEq
#print axioms playEq
end
end LatticePost.Wire
