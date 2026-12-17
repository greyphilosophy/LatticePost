import SeedLookup
import QuantumSpecial

/-! Classical signing and adaptive coherent access to two independent
    ideal setup functions. A small-vector query addresses one whole seed,
    allowing any controlled action on its eleven polynomials. -/
namespace LatticePost.Seeded
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

abbrev Seed := Tuple 32 256
abbrev ShortSeed := Tuple 64 256
abbrev RootValue := Seed × ShortSeed × Seed
abbrev Roots := Seed → RootValue
abbrev Shorts := ShortSeed → Witness
abbrev PublicTable := Seed → Matrix
abbrev World := Roots × Shorts

inductive Probe (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R]
  | root (r : Read b R Seed RootValue)
  | short (r : Read b R ShortSeed Witness)

/-- With the auxiliary tables fixed, a setup read fits the original
    challenge interface as a call whose challenge answer is ignored. -/
def fixedRead (r : Read b R X V) (h : X → V) : Reader b R where
  mix := r.mix
  undo := r.undo
  address _ := default
  respond _ := {
    perm := (lookup r h).perm
    twice := (lookup r h).twice
    fixed _ := rfl }

def lower (w : World) : Probe b R → Reader b R
  | .root r => fixedRead r w.1
  | .short r => fixedRead r w.2

inductive Tree (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] : Type 1
  | stop
  | submit (m : Frame) (s : Signature)
  | read (r : Reader b R) (next : Tree b R)
  | setup (r : Probe b R) (next : Tree b R)
  | see {B : Type} {l : Nat} (bs : Space B l) (lab : I → B) (next : B → Tree b R)
  | attempt (m : Frame) (next : Option Signature → Tree b R)

def freeze (w : World) : Tree b R → SearchQ b R
  | .stop => .stop
  | .submit m s => .submit m s
  | .read r next => .read r (freeze w next)
  | .setup r next => .read (lower w r) (freeze w next)
  | .see bs lab next => .see bs lab fun j => freeze w (next j)
  | .attempt m next => .attempt m fun o => freeze w (next o)

def Fits : Nat → Nat → Nat → Tree b R → Prop
  | _, _, _, .stop => True
  | q, _, _, .submit _ _ => 0 < q
  | q, t, k, .read _ next => 0 < q ∧ Fits (q-1) t k next
  | q, t, k, .setup _ next => 0 < q ∧ 0 < k ∧ Fits (q-1) t (k-1) next
  | q, t, k, .see _ _ next => ∀ j, Fits q t k (next j)
  | q, t, k, .attempt _ next => 0 < t ∧ ∀ o, Fits q (t-1) k (next o)

variable {q t k : Nat}

theorem counts (w : World) (tree : Tree b R) (fit : Fits q t k tree) :
    Within q t (freeze w tree) := by
  induction tree generalizing q t k with
  | stop => trivial
  | submit _ _ => exact fit
  | read _ _ ih => exact ⟨fit.1,ih fit.2⟩
  | setup _ _ ih => exact ⟨fit.1,ih fit.2.2⟩
  | see _ _ _ ih => exact fun j => ih j (fit j)
  | attempt _ _ ih => exact ⟨fit.1,fun o => ih o (fit.2 o)⟩

def Local (w : World) (z : X → World) (r : Probe b R) (h : Oracle) : Prop :=
  ∃ (g : Gate (coords (R := R) b)) (s : Block I X),
    (∀ u, (Adaptive.gate (lower w r) h).act u = g.act u ∘ s.plain.perm) ∧
    ∀ x u, (Adaptive.gate (lower (z x) r) h).act u = g.act u ∘ (s.alt x).perm

theorem unchanged (w : World) (z : X → World) (r : Probe b R) (h : Oracle)
    (x₀ : X) (same : ∀ x, lower (z x) r = lower w r) : Local w z r h := by
  let ident : Call (fun _ : I => x₀) := ⟨id,fun _ => rfl,fun _ => rfl⟩
  exact ⟨Adaptive.gate (lower w r) h,⟨_,ident,fun _ => ident,fun _ _ _ => rfl⟩,
    fun _ => rfl,fun x u => by rw [same]; rfl⟩

def switched (r : Read b R X V) (w : X → V) (v : V) : Block I X where
  addr := r.address
  plain := lookup r w
  alt x := lookup r (put w x v)
  off := by intro x i ne; simp only [lookup,put,if_neg ne]

theorem rootLocal (w : World) (a : RootValue) (r : Probe b R) (h : Oracle) :
    Local w (fun x => (put w.1 x a,w.2)) r h := by
  cases r with
  | root s => exact ⟨s.mix,switched s w.1 a,fun _ => rfl,fun _ _ => rfl⟩
  | short s => exact unchanged _ _ _ _ default (fun _ => rfl)

theorem shortLocal (w : World) (a : Witness) (r : Probe b R) (h : Oracle) :
    Local w (fun x => (w.1,put w.2 x a)) r h := by
  cases r with
  | root s => exact unchanged _ _ _ _ default (fun _ => rfl)
  | short s => exact ⟨s.mix,switched s w.2 a,fun _ => rfl,fun _ _ => rfl⟩

#print axioms counts
#print axioms rootLocal
#print axioms shortLocal
end
end LatticePost.Seeded
