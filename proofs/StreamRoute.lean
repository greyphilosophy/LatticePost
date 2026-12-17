import StreamView

/-! A query may superpose roles, addresses, polynomial indices and output
    lengths. Route it through two setup probes and one challenge read.
    No address or length is measured. -/
namespace LatticePost.Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

abbrev RequestX := Address × Nat
abbrev Access (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] :=
  Read b R RequestX (List Byte)

def take (s : Tape) (n : Nat) := List.ofFn (first n s)
def query (f : Address → Tape) (x : RequestX) := take (f x.1) x.2

def active (r : Access b R) : Option (List Byte) → Call r.address
  | none => ⟨id,fun _ => rfl,fun _ => rfl⟩
  | some z => r.respond z

def controlled (r : Access b R) (g : RequestX → Option (List Byte)) : Call r.address where
  perm i := (active r (g (r.address i))).perm i
  twice := by intro i; rw [(active r _).fixed i,Call.twice]
  fixed := by intro i; exact (active r _).fixed i

def piece (r : Access b R) (key : RequestX → X)
    (answer : V → RequestX → Option (List Byte)) (mix : Bool) : Read b R X V where
  mix := if mix then r.mix else same b
  undo := by cases mix; exact fun _ => rfl; exact r.undo
  address i := key (r.address i)
  respond v := {
    perm := (controlled r (answer v)).perm
    twice := (controlled r (answer v)).twice
    fixed := by intro i; rw [(controlled r _).fixed i] }

def rootKey : RequestX → Seed
  | (.root xi,_) => xi
  | _ => default

def shortKey : RequestX → ShortSeed
  | (.short s _,_) => s
  | _ => default

def challengeKey : RequestX → Input
  | (.challenge x,_) => x
  | _ => default

def rootAnswer (e : Aux) (v : RootValue) : RequestX → Option (List Byte)
  | (.root xi,n) => some (take (prepend (Seeded.encode v) (e.tail (.root xi))) n)
  | _ => none

def shortAnswer (e : Aux) (t : Pads) (v : Witness) : RequestX → Option (List Byte)
  | (.short s i,n) =>
    some (take (prepend (shortPrefix (patch shortWord (t.2 s) v i)) (e.tail (.short s i))) n)
  | _ => none

def lastAnswer (e : Aux) (t : Pads) (a : PublicTable) (v : Seeds)
    (x : RequestX) : Option (List Byte) :=
  match x.1 with
  | .root _ | .short _ _ => none
  | _ => some (query (view e default (routed t a default) (fun _ => v)) x)

def direct (r : Access b R) (s : Address → Tape) (u : I → R) :=
  (oracle b (lookup r (query s))).act (r.mix.act u)

variable (e : Aux) (t : Pads) (a : PublicTable) (w : World) (r : Access b R)

def stage1 := piece r rootKey (rootAnswer e) true
def stage2 := piece r shortKey (shortAnswer e t) false
def stage3 := piece r challengeKey (lastAnswer e t a) false

theorem controlledLookup (key : RequestX → X) (ans : V → RequestX → Option (List Byte))
    (mix : Bool) (h : X → V) :
    (lookup (piece r key ans mix) h).perm =
    (controlled r (fun x => ans (h (key x)) x)).perm := rfl

theorem routeState (h : Oracle) (u : I → R) :
    (Adaptive.gate (stage3 e t a r) h).act
      ((Adaptive.gate (lower w (.short (stage2 e t r))) h).act
        ((Adaptive.gate (lower w (.root (stage1 e r))) h).act u)) =
      direct r (view e w.1 (routed t a w.2) h) u := by
  let l := fun x => rootAnswer e (w.1 (rootKey x)) x
  let m := fun x => shortAnswer e t (w.2 (shortKey x)) x
  let n := fun x => lastAnswer e t a (h (challengeKey x)) x
  funext i
  change r.mix.act u ((controlled r l).perm
    ((controlled r m).perm ((controlled r n).perm i))) =
      r.mix.act u ((lookup r (query (view e w.1 (routed t a w.2) h))).perm i)
  apply congrArg
  simp only [controlled,Call.fixed,lookup]
  cases z : r.address i with
  | mk x len =>
    cases x <;> rfl

#print axioms controlledLookup
#print axioms routeState
end
end LatticePost.Stream
