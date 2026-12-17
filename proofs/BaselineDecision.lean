import StrongSecurity

/-! Standalone decision programs. A decision input is exactly a matrix
    and a full column. There is no external hash, oracle or signing port.
    Private draws and gates are mathematical objects, not free work. -/
namespace LatticePost.Baseline
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open FullColumn

inductive BitCircuit (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] : Type 1
  | emit (v : Bool)
  | gate (op : Gate (coords (R := R) b)) (next : BitCircuit b R)
  | see {B : Type} {l : Nat} (bs : Space B l) (lab : I → B) (next : B → BitCircuit b R)
  | draw {B : Type} {l : Nat} (bs : Space B l) (next : B → BitCircuit b R)

inductive Prep (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] : Type 1
  | draw {B : Type} {l : Nat} (bs : Space B l) (next : B → Prep b R)
  | launch (u : I → R) (norm : energy (coords b) u = 1) (tree : BitCircuit b R)

def accept : BitCircuit b R → (I → R) → R
  | .emit v, u => if v then energy (coords b) u else 0
  | .gate op next, u => accept next (op.act u)
  | .see bs lab next, u => sum bs.xs fun j => accept (next j) (part lab j u)
  | .draw bs next, u => avg bs.xs fun j => accept (next j) u

def execute : Prep b R → R
  | .draw bs next => avg bs.xs fun j => execute (next j)
  | .launch u _ tree => accept tree u

abbrev Decision (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] :=
  Matrix → Relation → Prep b R

def rate (p : Decision b R) := advantage (fun a col => execute (p a col))

variable {O : Type} (judge : O → Option Check) (h : Oracle)

def answer : Option Check → Bool
  | none => false
  | some c => c.accept (h c.input)

def internal (flip : Bool) : Client b R O → BitCircuit b R
  | .abort => .emit flip
  | .send o => .emit (if flip then !(answer h (judge o)) else answer h (judge o))
  | .read op next => .gate (Adaptive.gate op h) (internal flip next)
  | .see bs lab next => .see bs lab fun j => internal flip (next j)
  | .sample next => .draw Wide.bundles fun z => .draw seeds fun v => internal flip (next z v)

theorem internalEq (tree : Client b R O) (u : I → R) (flip : Bool) :
    accept (internal judge h flip tree) u =
      if flip then decline judge h tree u else QuantumForgery.eval judge h tree u := by
  induction tree generalizing u with
  | abort => cases flip <;> rfl
  | send o =>
    cases flip <;> simp only [internal,accept,decline,QuantumForgery.eval] <;> cases judge o with
    | none => rfl
    | some c => cases hc : c.accept (h c.input) <;> simp [answer,value,winValue,hc]
  | read op next ih => rw [internal,accept,ih]; cases flip <;> rfl
  | see bs lab next ih =>
    cases flip <;> simp only [internal,accept,ih,decline,QuantumForgery.eval,Bool.false_eq_true,if_false,if_true]
  | sample next ih =>
    cases flip <;> simp only [internal,accept,ih,decline,QuantumForgery.eval,Bool.false_eq_true,if_false,if_true]

variable (coins : Space X m) (aux : X → Aux)
open RoundedBridge

def pairedClient (p : Player b R X) : Decision b R := fun a col =>
  .draw (backgrounds coins) fun z =>
    let pub := Ordinary.compress col
    let test := RoundedBridge.check aux z a pub
    .draw bits fun flip =>
      if flip then .draw Ordinary.coins fun v => .draw tables fun base =>
        .launch ((lift p).start z a pub v) ((lift p).norm z a pub v)
          (internal test base true ((lift p).tree z a pub v))
      else .draw tables fun base =>
        .launch (p.start z a col) (p.norm z a col) (internal test base false (p.tree z a col))

theorem fairDraw (f : Bool → R) :
    avg bits.xs f = (2:R)⁻¹ * (f false + f true) := by
  simp only [avg,bits,List.length_cons,List.length_nil,sum,List.map_cons,List.map_nil,
    List.foldr_cons,List.foldr_nil,Semiring.add_zero]
  rw [Semiring.ofNat_eq_natCast 2]
  rfl

theorem pairedRate (p : Player b R X) :
    rate (pairedClient coins aux p) = RoundedBridge.gap coins aux p := by
  unfold rate RoundedBridge.gap
  apply congrArg advantage
  funext a col
  simp only [pairedClient,execute,RoundedBridge.test]
  apply congrArg (avg (backgrounds coins).xs)
  funext z
  rw [fairDraw]
  simp only [Bool.false_eq_true,if_false,if_true,execute,internalEq,paired,atFull,RoundedBridge.miss]

def directClient (p : Player b R X Check) : Decision b R := fun a col =>
  .draw (backgrounds coins) fun z => .draw tables fun base =>
    .launch (p.start z a col) (p.norm z a col) (internal some base false (p.tree z a col))

theorem directRate (p : Player b R X Check) :
    rate (directClient coins p) = DirectWork.distinguish coins p := by
  unfold rate DirectWork.distinguish
  apply congrArg advantage
  funext a col
  simp only [directClient,execute,internalEq,Bool.false_eq_true,if_false]

#print axioms internalEq
#print axioms fairDraw
#print axioms pairedRate
#print axioms directRate
end
end LatticePost.Baseline
