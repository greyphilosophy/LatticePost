import WireDispatch

/-! One raw byte interface for outside reads and the internal hash consumers. -/
namespace LatticePost.Wire
open Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

abbrev Source := Raw → Stream.Tape
def source (f : Address → Stream.Tape) : Source := fun x => f (dispatch x)

theorem onRole (f : Address → Stream.Tape) (a : Role) :
    source f (render a) = f (typed a) := by rw [source,dispatchRender]

def rawDigest (f : Source) (pk : List Byte) (p : Payload) : Digest :=
  let tr := first 64 (f (false,pk))
  first 64 (f (false,messageBytes tr p))

def rawH (f : Source) : Oracle := fun x => first 48 (f (false,challengeBytes x))
def rawBall (f : Source) (v : Seeds) := f (false,List.ofFn v)
def rawExpand (f : Source) : Expand := fun v => expandTape (rawBall f v)
def rawBad (f : Source) (v : Seeds) := decide ((sample (rawBall f v) 248).length ≠ 49)

variable (e : Aux) (r : Roots) (pad : Pads) (h : Oracle)
def external := source (view e r pad h)

theorem rootAgrees (xi : Seed) :
    first 128 (external e r pad h (false,List.ofFn xi ++ [6,5])) = Seeded.encode (r xi) := by
  change first 128 (source (view e r pad h) (render (.root xi))) = _
  rw [onRole]
  exact headBytes _ _

theorem matrixAgrees (rho : Seed) (i : Fin 30) :
    first 1023 (external e r pad h (true,matrixBytes rho i)) = matrixPrefix (pad.1 rho i) := by
  change first 1023 (source (view e r pad h) (render (.matrix rho i))) = _
  rw [onRole]
  exact headBytes _ _

theorem shortAgrees (s : ShortSeed) (i : Fin 11) :
    first 500 (external e r pad h (false,shortBytes s i)) = shortPrefix (pad.2 s i) := by
  change first 500 (source (view e r pad h) (render (.short s i))) = _
  rw [onRole]
  exact headBytes _ _

theorem digestAgrees (rho : Seed) (pub : Ordinary.Public) (p : Payload) :
    rawDigest (external e r pad h) (publicBytes rho pub) p = digest e rho pub (asFrame p) := by
  change first 64 (source (view e r pad h)
    (render (.message (first 64 (source (view e r pad h) (render (.keyHash rho pub)))) p))) = _
  rw [onRole,onRole]
  rfl

theorem hashAgrees : rawH (external e r pad h) = h := by
  funext x
  change first 48 (source (view e r pad h) (render (.challenge x))) = _
  rw [onRole]
  exact headBytes _ _

theorem ballAgrees (v : Seeds) : rawBall (external e r pad h) v = ballTape e v := by
  exact onRole (view e r pad h) (.ball v)

theorem expansionAgrees : rawExpand (external e r pad h) = expansion e := by
  funext v; rw [rawExpand,ballAgrees]; rfl

theorem badAgrees : rawBad (external e r pad h) = bad e := by
  funext v; rw [rawBad,ballAgrees]; rfl

abbrev ByteRead (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] :=
  Read b R Request (List Byte)

def adapt (op : ByteRead b R) : Access b R where
  mix := op.mix
  undo := op.undo
  address i := route (op.address i)
  respond v := {
    perm := (op.respond v).perm
    twice := (op.respond v).twice
    fixed := fun i => congrArg route ((op.respond v).fixed i) }

def rawStep (op : ByteRead b R) (f : Source) (u : I → R) :=
  (oracle b (lookup op (fun x => Stream.take (f x.1) x.2))).act (op.mix.act u)

theorem adaptEq (op : ByteRead b R) (f : Address → Stream.Tape) (u : I → R) :
    rawStep op (source f) u = direct (adapt op) f u := rfl

theorem stateEq (op : ByteRead b R) (a : PublicTable) (w : World) (u : I → R) :
    (Adaptive.gate (stage3 e pad a (adapt op)) h).act
      ((Adaptive.gate (lower w (.short (stage2 e pad (adapt op)))) h).act
        ((Adaptive.gate (lower w (.root (stage1 e (adapt op)))) h).act u)) =
      rawStep op (external e w.1 (routed pad a w.2) h) u :=
  routeState e pad a w (adapt op) h u

#print axioms rootAgrees
#print axioms matrixAgrees
#print axioms shortAgrees
#print axioms digestAgrees
#print axioms hashAgrees
#print axioms ballAgrees
#print axioms expansionAgrees
#print axioms badAgrees
#print axioms adaptEq
#print axioms stateEq
end
end LatticePost.Wire
