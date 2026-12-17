import QuantumLayers

/-! Finite adaptive signing game. Every measured branch carries its squared norm. -/
namespace LatticePost.Adaptive
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform
noncomputable section
attribute [local instance] Semiring.natCast
variable {R I X Y : Type} {n k : Nat} [CommRing R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n} {N c t : Nat}

/-- A binary measurement, including the witness for its other outcome. -/
structure Outcome (b : Space I n) (R : Type) [CommRing R] [LinearOrder R] [OrderedRing R] where
  yes : Op (coords (R := R) b)
  no : Op (coords (R := R) b)
  split : ∀ u, probability yes u + probability no u = energy (coords b) u

def binary (b : Space I n) (p : I → Prop) : Outcome b R where
  yes := test b p
  no := test b (fun i => ¬p i)
  split := splitEnergy b p

/-- A tree may measure at any time. It can request one attempt on any
    profile and branch on its classical output, including rejection. -/
inductive PlayQ (b : Space I n) (R : Type) [CommRing R] [LinearOrder R] [OrderedRing R] : Type 1
  | stop (event : Outcome b R)
  | read (r : Reader b R) (next : PlayQ b R)
  | see {B : Type} {l : Nat} (bs : Space B l) (label : I → B) (next : B → PlayQ b R)
  | sign (m : Wide.Msg) (next : Option Signature → PlayQ b R)

/-- c starts at one. Every external read or trial ticks this clock.
    The independent t counter limits total signing attempts. -/
def FitsQ (N : Nat) : Nat → Nat → PlayQ b R → Prop
  | c, _, .stop _ => c ≤ N
  | c, t, .read _ next => c < N ∧ FitsQ N (c+1) t next
  | c, t, .see _ _ next => c ≤ N ∧ ∀ j, FitsQ N c t (next j)
  | c, t, .sign _ next => c < N ∧ 0 < t ∧ ∀ o, FitsQ N (c+1) (t-1) (next o)

variable [Fractions R]

def play (act : Wide.Action) : PlayQ b R → Oracle → (I → R) → R
  | .stop e, _, u => probability e.yes u
  | .read r next, h, u => play act next h ((gate r h).act u)
  | .see bs lab next, h, u => sum bs.xs fun j => play act (next j) h (part lab j u)
  | .sign m next, h, u => avg Wide.bundles.xs fun d => avg seeds.xs fun v =>
      let a := act m d v h
      play act (next a.1) a.2 u

theorem zeroState (act : Wide.Action) (p : PlayQ b R) (h : Oracle) (u : I → R)
    (hu : energy (coords b) u = 0) : play act p h u = 0 := by
  induction p generalizing h u with
  | stop e =>
    have a := positiveEnergy b (e.yes.act u)
    have d := e.yes.forward u
    rw [play,probability]
    grind
  | read r next ih =>
    rw [play]
    exact ih _ _ ((gate r h).preserve u |>.trans hu)
  | see bs lab next ih =>
    rw [play]
    refine Eq.trans ?_ (sumZero bs.xs)
    apply congrArg (sum bs.xs)
    funext j
    have low := positiveEnergy b (part lab j u)
    have high : energy (coords b) (part lab j u) ≤ energy (coords b) u := contract b _ _
    exact ih j _ _ (by grind)
  | sign m next ih =>
    rw [play]
    simp only [ih _ _ u hu,avgZero]

theorem branchScore (act : Wide.Action) (next : Seeds → PlayQ b R)
    (v : Seeds) (h : Oracle) (u : I → R) :
    sum seeds.xs (fun j => play act (next j) h (select v j u)) =
      play act (next v) h u := by
  refine Eq.trans ?_ (oneAddress seeds v _)
  apply congrArg (sum seeds.xs)
  funext j
  unfold select
  split
  · rename_i e; subst j; rfl
  · exact zeroState _ _ _ _ energyZero

/-- For a fixed table, a full continuation is a probabilistic test
    even when its later operations depend on earlier measurements. -/
theorem commonTail (act : Wide.Action) (p : PlayQ b R) (h : Oracle)
    (u w : I → R) (s : R) (hs : 0 ≤ s) :
    s * (play act p h u - play act p h w) ≤ energy (coords b) u + s^2 * sep b u w := by
  induction p generalizing h u w with
  | stop e => exact eventGap b e.yes u w s hs
  | read r next ih =>
    rw [play,play]
    have a := ih h ((gate r h).act u) ((gate r h).act w)
    rw [Gate.preserve,isometry] at a
    exact a
  | see bs lab next ih =>
    have a := sumLe bs.xs (fun j => ih j h (part lab j u) (part lab j w))
    rw [scalar,sumSub,sumAdd,scalar,splitDistance] at a
    unfold part at a
    rw [partition] at a
    exact a
  | sign m next ih =>
    have a := avgLe Wide.bundles.xs fun d => avgLe seeds.xs fun v =>
      ih (act m d v h).1 (act m d v h).2 u w
    simp only [avgMul,avgSub,avgConst _ Wide.nonempty,avgConst _ seedCount] at a
    exact a

abbrev Scheme := Rules Input Seeds Wide.Bundle Wide.Msg Signature

/-- Exact distributional identity after a successful-only write.
    Neither measurements nor adaptive choices require a new shift. -/
theorem slideGame (a : Matrix) (sk : Secrets) (f : Expand) (p : PlayQ b R)
    (h : Oracle) (u : I → R) :
    play (fresh (Wide.honest a sk f)) p h u =
    play (Wide.simulated a (relation a sk) f) p h u := by
  induction p generalizing h u with
  | stop => rfl
  | read r next ih => rw [play,play,ih]
  | see bs lab next ih =>
    rw [play,play]
    apply congrArg (sum bs.xs)
    funext j
    exact ih _ _ _
  | sign m next ih =>
    let act := Wide.simulated a (relation a sk) f
    let test := fun q : Wide.Bundle × Seeds =>
      play act (next (act m q.1 q.2 h).1) (act m q.1 q.2 h).2 u
    refine Eq.trans ?_ (rearrange Wide.bundles seeds test (Wide.slide sk f) (Wide.undoSlide sk f)
      (fun p => by simp only [Wide.slide,Wide.undoSlide,undoMove])
      (fun p => by simp only [Wide.slide,Wide.undoSlide,moveUndo]))
    rw [play]
    apply congrArg (avg Wide.bundles.xs)
    funext d
    apply congrArg (avg seeds.xs)
    funext v
    have e := Wide.stepEq a sk f m (d,v) h
    change fresh (Wide.honest a sk f) m d v h = _ at e
    simp only [e]
    exact ih _ _ _

#print axioms commonTail
#print axioms slideGame
end
end LatticePost.Adaptive
