import QuantumSpecial

/-! The charged event is dominated by genuine collision success.
    This client returns only two frames. Its judge has no oracle access. -/
namespace LatticePost.QuantumForgery
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n k : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

abbrev FramePair := Option (Frame × Frame)

variable (d : DigestFn)

def publishPair (a : Matrix) (p : Ordinary.Public) (f : Expand) : Emit FramePair := fun past _ m s =>
  (matchDigest d (atCommitment past (commitment a p f s)) m).map fun old => (old,m)

def validPair : FramePair → Prop
  | none => False
  | some (old,m) => old ≠ m ∧ d old = d m

def countPairs (base : Oracle) : Client b R FramePair → (I → R) → R
  | .abort, _ => 0
  | .send o, u => if validPair d o then energy (coords b) u else 0
  | .read r next, u => countPairs base next ((Adaptive.gate r base).act u)
  | .see bs lab next, u => sum bs.xs fun j => countPairs base (next j) (part lab j u)
  | .sample next, u => avg Wide.bundles.xs fun z => avg seeds.xs fun v =>
      countPairs base (next z v) u

theorem pairLe (a : Matrix) (p : Ordinary.Public) (t : Relation) (f : Expand)
    (tree : SearchQ b R) (past : Issued Frame) (w : View) (h : Oracle) (u : I → R) :
    eval (collision d) h (client a t f d (witness a p f d) tree past w) u ≤
    countPairs d h (client a t f d (publishPair d a p f) tree past w) u := by
  induction tree generalizing past w u with
  | stop => rw [client,client,eval,countPairs]; exact Preorder.le_refl _
  | submit m s =>
    simp only [client,eval,countPairs,witness,publishPair]
    cases matchDigest d (atCommitment past (commitment a p f s)) m with
    | none => simp only [Option.map_none,collision,value,validPair,if_false]; exact Preorder.le_refl _
    | some old =>
      simp only [Option.map_some,collision,validPair]
      split
      · rw [value,winValue]
        split
        · exact Preorder.le_refl _
        · exact positiveEnergy b u
      · rw [value]; exact Preorder.le_refl _
  | read r next ih => rw [client,client,eval,countPairs]; exact ih _ _ _
  | see bs lab next ih =>
    rw [client,client,eval,countPairs]
    exact sumLe _ (fun j => ih j _ _ _)
  | attempt m next ih =>
    rw [client,client,eval,countPairs]
    exact avgLe _ (fun _ => avgLe _ (fun _ => ih _ _ _ _))

variable {q t : Nat} (g : Case b R q t)

def collisionScore (a : Matrix) (col : Relation) : R :=
  let p := Ordinary.compress col
  let dig := g.digest a p
  avg tables.xs fun h =>
    countPairs dig h (client a col g.expand dig (publishPair dig a p g.expand)
      (g.strategy a p) [] []) (g.start a p)

theorem collisionBound : uniform (pairScore g) ≤ uniform (collisionScore g) :=
  avgLe _ (fun _ => avgLe _ (fun _ => avgLe _ (fun _ => pairLe _ _ _ _ _ _ _ _ _ _)))

theorem reduction (hq : q ≤ 2^125) (ht : t ≤ 2^104) :
    lp g ≤ structured (rounded g) + 2 * advantage (pairedTest g) +
      uniform (collisionScore g) + (Nat.cast (2^918 : Nat) : R)⁻¹ :=
  Preorder.le_trans (comparison g hq ht)
    (OrderedAdd.add_le_add (OrderedAdd.add_le_add (Preorder.le_refl _) (collisionBound g))
      (Preorder.le_refl _))

#print axioms pairLe
#print axioms collisionBound
#print axioms reduction
end
end LatticePost.QuantumForgery
