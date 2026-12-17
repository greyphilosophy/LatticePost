import QuantumFlag
import WideChecks
import PublicReader

/-! Mixed-profile quantum forgery game. The strategy and initial state
    see the rounded public key. The history counts every attempted frame. -/
namespace LatticePost.QuantumForgery
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n k : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

inductive SearchQ (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] : Type 1
  | stop
  | submit (m : Frame) (s : Signature)
  | read (r : Reader b R) (next : SearchQ b R)
  | see {B : Type} {l : Nat} (bs : Space B l) (label : I → B) (next : B → SearchQ b R)
  | attempt (m : Frame) (next : Option Signature → SearchQ b R)

/-- q includes the verifier's last read on every submitting path. -/
def Within : Nat → Nat → SearchQ b R → Prop
  | _, _, .stop => True
  | q, _, .submit _ _ => 0 < q
  | q, t, .read _ next => 0 < q ∧ Within (q-1) t next
  | q, t, .see _ _ next => ∀ j, Within q t (next j)
  | q, t, .attempt _ next => 0 < t ∧ ∀ o, Within q (t-1) (next o)

structure Case (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R]
    (q t : Nat) where
  expand : Expand
  digest : Matrix → Ordinary.Public → DigestFn
  strategy : Matrix → Ordinary.Public → SearchQ b R
  start : Matrix → Ordinary.Public → I → R
  norm : ∀ a p, energy (coords b) (start a p) = 1
  budget : ∀ a p, Within q t (strategy a p)

variable (a : Matrix) (p : Ordinary.Public) (f : Expand) (d : DigestFn)

def lpCheck (past : List Frame) (m : Frame) (s : Signature) : Check :=
  ⟨Ordinary.checkPoint a p f (d m) s,fun v => decide (Win past m s v)⟩

def winValue (c : Check) (h : Oracle) (weight : R) : R :=
  if c.accept (h c.input) then weight else 0

def runQ (act : Wide.Action) : SearchQ b R → List Frame → Oracle → (I → R) → R
  | .stop, _, _, _ => 0
  | .submit m s, past, h, u => winValue (lpCheck a p f d past m s) h (energy (coords b) u)
  | .read r next, past, h, u => runQ act next past h ((Adaptive.gate r h).act u)
  | .see bs lab next, past, h, u => sum bs.xs fun j => runQ act (next j) past h (part lab j u)
  | .attempt m next, past, h, u => avg Wide.bundles.xs fun z => avg seeds.xs fun v =>
      let out := act (request d m) z v h
      runQ act (next out.1) (m::past) out.2 u

def compile : SearchQ b R → List Frame → PlayQ (extra b) R
  | .stop, _ => .stop (binary (extra b) (fun _ => False))
  | .submit m s, past => finish b (lpCheck a p f d past m s)
  | .read r next, past => .read (liftRead r) (compile next past)
  | .see bs lab next, past => .see bs (fun j => lab j.2) fun j => compile (next j) past
  | .attempt m next, past => .sign (request d m) fun o => compile (next o) (m::past)

theorem fitCompile {N q t c : Nat} (tree : SearchQ b R) (past : List Frame)
    (fit : Within q t tree) (cap : c + q + t ≤ N) :
    FitsQ N c t (compile a p f d tree past) := by
  induction tree generalizing q t c past with
  | stop => rw [compile,FitsQ]; omega
  | submit m s => rw [Within] at fit; rw [compile,finish,FitsQ,FitsQ]; omega
  | read r next ih =>
    rw [Within] at fit
    rw [compile,FitsQ]
    exact ⟨by omega,ih _ fit.2 (by omega)⟩
  | see bs lab next ih =>
    rw [Within] at fit
    rw [compile,FitsQ]
    exact ⟨by omega,fun j => ih j _ (fit j) cap⟩
  | attempt m next ih =>
    rw [Within] at fit
    rw [compile,FitsQ]
    exact ⟨by omega,fit.1,fun o => ih o _ (fit.2 o) (by omega)⟩

theorem compileEq (act : Wide.Action) (tree : SearchQ b R) (past : List Frame)
    (h : Oracle) (u : I → R) :
    Adaptive.play act (compile a p f d tree past) h (blank u) =
      runQ a p f d act tree past h u := by
  induction tree generalizing past h u with
  | stop =>
    rw [compile,Adaptive.play,runQ,probability]
    have e : project (fun _ => False) (blank u) = fun _ => 0 := by funext i; simp [project]
    simp only [binary,test,e,energyZero]
  | submit m s => rw [compile,runQ,finishScore,winValue]
  | read r next ih => rw [compile,Adaptive.play,runQ,liftAct,ih]
  | see bs lab next ih =>
    rw [compile,Adaptive.play,runQ]
    apply congrArg (sum bs.xs)
    funext j
    rw [liftPart,ih]
  | attempt m next ih =>
    rw [compile,Adaptive.play,runQ]
    apply congrArg (avg Wide.bundles.xs)
    funext z
    apply congrArg (avg seeds.xs)
    funext v
    exact ih _ _ _ _

#print axioms fitCompile
#print axioms compileEq
end
end LatticePost.QuantumForgery
