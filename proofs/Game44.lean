import Verdict44
import Quantum44

/-! Compile the actual strong packet event, with its final verification
    read, to the adaptive signing theorem. All attempts are classical. -/
namespace LatticePost.Sign44.Security
open Lean.Grind PointMass Classical Hidden Coherent
open Adaptive (avg avgAdd avgSub avgConst avgLe avgSwap avgMul)
noncomputable section
set_option exponentiation.threshold 48000
attribute [local instance] Semiring.natCast
variable {R I : Type} {n : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

open Coherent.Flag (finish blank blankNorm liftRead liftAct liftPart finishScore)

inductive Search (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] : Type 1
  | stop
  | submit (e : Entry)
  | read (r : Reader b R) (next : Search b R)
  | see {B : Type} {l : Nat} (bs : Space B l) (label : I → B) (next : B → Search b R)
  | attempt (m : Payload) (next : Option Signature → Search b R)

def Within : Nat → Nat → Search b R → Prop
  | _, _, .stop => True
  | q, _, .submit _ => 0 < q
  | q, t, .read _ next => 0 < q ∧ Within (q-1) t next
  | q, t, .see _ _ next => ∀ j, Within q t (next j)
  | q, t, .attempt _ next => 0 < t ∧ ∀ o, Within q (t-1) (next o)

structure Plan (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] where
  expand : Matrix → Public → Expand
  digest : Matrix → Public → List Stream.Byte → Digest
  strategy : Matrix → Public → Search b R
  start : Matrix → Public → I → R
  norm : ∀ a p, energy (coords b) (start a p) = 1
  fit : ∀ a p, Within (2^128) (2^128) (strategy a p)

def Plan.ctx (plan : Plan b R) (a : Matrix) (p : Public) : Context :=
  ⟨a,p,plan.expand a p,plan.digest a p⟩

variable (ctx : Context)
def judge (past : Log) (e : Entry) : Flag.Check :=
  ⟨address ctx e,fun v => decide (eligible past e ∧ e.sig.1 = v)⟩

def value (event : Prop) (weight : R) := if event then weight else 0

def game (act : Action) : Search b R → Log → Oracle → (I → R) → R
  | .stop, _, _, _ => 0
  | .submit e, past, h, u => value (win ctx past h e) (energy (coords b) u)
  | .read r next, past, h, u => game act next past h ((Coherent.gate r h).act u)
  | .see bs lab next, past, h, u => sum bs.xs fun j => game act (next j) past h (part lab j u)
  | .attempt m next, past, h, u => avg bundles.xs fun z => avg seeds.xs fun v =>
      let out := act (askFor ctx m) z v h
      game act (next out.1) (record past m out.1) out.2 u

def compile : Search b R → Log → PlayQ (Flag.extra b) R
  | .stop, _ => .stop (binary (Flag.extra b) (fun _ => False))
  | .submit e, past => finish b (judge ctx past e)
  | .read r next, past => .read (liftRead r) (compile next past)
  | .see bs lab next, past => .see bs (fun j => lab j.2) fun j => compile (next j) past
  | .attempt m next, past => .sign (askFor ctx m) fun o => compile (next o) (record past m o)

theorem fitCompile {N q t c : Nat} (tree : Search b R) (past : Log)
    (fit : Within q t tree) (cap : c + q + t ≤ N) :
    FitsQ N c t (compile ctx tree past) := by
  induction tree generalizing q t c past with
  | stop => rw [compile,FitsQ]; omega
  | submit e => rw [Within] at fit; rw [compile,finish,FitsQ,FitsQ]; omega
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

theorem compileEq (act : Action) (tree : Search b R) (past : Log)
    (h : Oracle) (u : I → R) :
    play act (compile ctx tree past) h (blank u) = game ctx act tree past h u := by
  induction tree generalizing past h u with
  | stop =>
    rw [compile,play,game,probability]
    have e : project (fun _ => False) (blank u) = fun _ => 0 := by funext i; simp [project]
    simp only [binary,test,e,energyZero]
  | submit e =>
    rw [compile,game,finishScore]
    simp only [judge,decide_eq_true_eq,value,win]
    split <;> rfl
  | read r next ih => rw [compile,play,game,liftAct,ih]
  | see bs lab next ih =>
    rw [compile,play,game]
    apply congrArg (sum bs.xs)
    funext j
    rw [liftPart,ih]
  | attempt m next ih =>
    rw [compile,play,game]
    apply congrArg (avg bundles.xs)
    funext z
    apply congrArg (avg seeds.xs)
    funext v
    exact ih _ _ _ _

variable (plan : Plan b R)
def scoreAt (a : Matrix) (p : Public) (act : Action) :=
  avg tables.xs fun h =>
    game (plan.ctx a p) act (plan.strategy a p) [] h (plan.start a p)

def actualAt (sk : Secrets) (a : Matrix) :=
  let p := compress (relation a sk)
  scoreAt plan a p (ClassicalGame.real (honest a sk (plan.expand a p)))

def idealAt (a : Matrix) (t : Full) :=
  let p := compress t
  scoreAt plan a p (simulated a t (plan.expand a p))

theorem replacement (sk : Secrets) :
    avg setups.xs (actualAt plan sk) - avg setups.xs (fun a => idealAt plan a (relation a sk))
      ≤ (Nat.cast (2^880 : Nat) : R)⁻¹ := by
  let p := fun a => compress (relation a sk)
  let tree := fun a => compile (plan.ctx a (p a)) (plan.strategy a (p a)) []
  have fit (a) : FitsQ (limit+1) 1 (2^128) (tree a) :=
    fitCompile _ _ _ (plan.fit _ _) (by decide +kernel)
  have norm (a) : energy (coords (Flag.extra b)) (blank (plan.start a (p a))) ≤ 1 := by
    rw [blankNorm,plan.norm]
    exact Preorder.le_refl _
  have le := (signingSimulation (fun _ => sk) (fun a => plan.expand a (p a)) tree fit
    _ norm).1
  simp only [experiment,scoreQ,tree,compileEq] at le
  exact le

#print axioms fitCompile
#print axioms compileEq
#print axioms replacement
end
end LatticePost.Sign44.Security
