import QuantumCertificate

/-! Reserve one bit for the final classical verifier. The search runs
    on its original basis until a single counted read writes the bit. -/
namespace LatticePost.QuantumForgery
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
noncomputable section
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n k : Nat} [CommRing R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

def bits : Space Bool 2 where
  xs := [false,true]
  size := rfl
  once := by decide
  all := by decide

abbrev extra (b : Space I n) := product bits b
def blank (u : I → R) : Bool × I → R := fun p => if p.1 then 0 else u p.2

private theorem splitIP (b : Space I n) (u w : Bool × I → R) :
    (coords (extra b)).ip u w =
    (coords b).ip (fun i => u (false,i)) (fun i => w (false,i)) +
    (coords b).ip (fun i => u (true,i)) (fun i => w (true,i)) := by
  simp only [coords,extra,productSum]
  change _ + (_ + (0:R)) = _
  rw [Semiring.add_zero]

theorem blankNorm (b : Space I n) (u : I → R) :
    energy (coords (extra b)) (blank u) = energy (coords b) u := by
  rw [energy,splitIP]
  change energy (coords b) u + energy (coords b) (fun _ => (0:R)) = _
  rw [energyZero,Semiring.add_zero]

def extend (f : (I → R) → I → R) (u : Bool × I → R) (p : Bool × I) :=
  if p.1 then u p else f (fun i => u (false,i)) p.2

private theorem extendNorm (b : Space I n) (f : (I → R) → I → R)
    (small : ∀ v, energy (coords b) (f v) ≤ energy (coords b) v)
    (u : Bool × I → R) :
    energy (coords (extra b)) (extend f u) ≤ energy (coords (extra b)) u := by
  rw [energy,energy,splitIP,splitIP]
  exact OrderedAdd.add_le_add (small _) (Preorder.le_refl _)

def extendGate (g : Gate (coords (R := R) b)) : Gate (coords (R := R) (extra b)) where
  act := extend g.act
  back := extend g.back
  forward := extendNorm b _ g.forward
  reverse := extendNorm b _ g.reverse
  preserve := by
    intro u
    rw [energy,energy,splitIP,splitIP]
    exact congrArg (· + _) (g.preserve (fun i => u (false,i)))
  adj := by
    intro u w
    rw [splitIP,splitIP]
    exact congrArg (· + _) (g.adj (fun i => u (false,i)) (fun i => w (false,i)))

def liftRead (r : Reader b R) : Reader (extra b) R where
  mix := extendGate r.mix
  undo := by
    intro u
    funext p
    rcases p with ⟨flag,i⟩
    cases flag
    · exact congrFun (r.undo (fun j => u (false,j))) i
    · rfl
  address p := r.address p.2
  respond z := {
    perm p := (p.1,(r.respond z).perm p.2)
    twice := by intro p; simp only [Call.twice]
    fixed := by intro p; exact (r.respond z).fixed p.2 }

theorem liftAct (r : Reader b R) (h : Oracle) (u : I → R) :
    (Adaptive.gate (liftRead r) h).act (blank u) = blank ((Adaptive.gate r h).act u) := by
  funext p
  rcases p with ⟨flag,i⟩
  cases flag <;> rfl

omit [LinearOrder R] [OrderedRing R] in
theorem liftPart (lab : I → X) (j : X) (u : I → R) :
    part (fun p : Bool × I => lab p.2) j (blank u) = blank (part lab j u) := by
  funext p
  rcases p with ⟨flag,i⟩
  cases flag <;> simp [part,project,blank]

def same (b : Space I n) : Gate (coords (R := R) b) where
  act := id
  back := id
  adj _ _ := rfl
  forward _ := Preorder.le_refl _
  reverse _ := Preorder.le_refl _
  preserve _ := rfl

structure Check where
  input : Input
  accept : Seeds → Bool

def finalRead (b : Space I n) (c : Check) : Reader (extra b) R where
  mix := same _
  undo _ := rfl
  address _ := c.input
  respond z := {
    perm p := (if c.accept z then !p.1 else p.1,p.2)
    twice := by intro p; cases c.accept z <;> simp
    fixed _ := rfl }

def finish (b : Space I n) (c : Check) : PlayQ (extra b) R :=
  .read (finalRead b c) (.stop (binary (extra b) (fun p => p.1 = true)))

variable [Fractions R]

theorem finishScore (b : Space I n) (c : Check) (act : Wide.Action)
    (h : Oracle) (u : I → R) :
    Adaptive.play act (finish b c) h (blank u) =
      if c.accept (h c.input) then energy (coords b) u else 0 := by
  rw [finish,Adaptive.play,Adaptive.play,probability,energy,splitIP]
  cases e : c.accept (h c.input) <;>
    simp only [binary,test,project,Adaptive.gate,finalRead,Gate.after,oracle,same,lookup,
      Function.comp_apply,id_eq,blank,e,Bool.false_eq_true,if_false,if_true,Bool.not_true]
  · change energy (coords b) (fun _ => (0:R)) + energy (coords b) (fun _ => (0:R)) = 0
    rw [energyZero,Semiring.add_zero]
  · change energy (coords b) (fun _ => (0:R)) + energy (coords b) u = _
    rw [energyZero]; grind

#print axioms blankNorm
#print axioms liftAct
#print axioms liftPart
#print axioms finishScore
end
end LatticePost.QuantumForgery
