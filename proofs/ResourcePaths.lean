import WireTargetBudget

/-! Charge the two actual read-only clients on every classical path.
    The price vector is for work added by the reduction. The underlying
    strategy, including its measurements and local gates, is charged separately. -/
namespace LatticePost.Resources
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X O : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

structure Prices where
  outside : Nat
  attempt : Nat
  finish : Nat

def allowance (p : Prices) (r t : Nat) := r*p.outside + t*p.attempt + p.finish

/-- A raw read lowers to two fixed setup calls and one challenge call.
    Only the last call needs to route through the mutable view. The final
    verdict is charged even if the submitted answer is filtered out. -/
inductive Funded (p : Prices) (cap : Nat) :
    Nat → QuantumForgery.Client b R O → Prop where
  | abort (credit) : Funded p cap credit .abort
  | send (credit) (o : O) (paid : p.finish ≤ credit) : Funded p cap credit (.send o)
  | see {B : Type} {k : Nat} (bs : Space B k) (lab : I → B) (next) (credit)
      (all : ∀ j, Funded p cap credit (next j)) :
      Funded p cap credit (.see bs lab next)
  | outside (credit) (e : Aux) (pad : Pads) (mat : PublicTable) (world : World)
      (op : Access b R) (view : View) (next)
      (size : view.length ≤ cap) (rest : Funded p cap credit next) :
      Funded p cap (p.outside + credit)
        (.read (lower world (.root (stage1 e op))) <|
         .read (lower world (.short (stage2 e pad op))) <|
         .read (QuantumForgery.route (stage3 e pad mat op) view) next)
  | sample (credit) (next)
      (all : ∀ z v, Funded p cap credit (next z v)) :
      Funded p cap (p.attempt + credit) (.sample next)

/-- The fixed setup operations ignore the original challenge and every
    private override. This equality avoids two redundant scans per call. -/
theorem setupFree (world : World) (op : Probe b R) (w : View) :
    QuantumForgery.route (lower world op) w = lower world op := by cases op <;> rfl

variable (p : Prices) (cap : Nat)

theorem perPath (a : Matrix) (col : Relation) (f : Expand) (d : DigestFn) (emit : Emit O)
    (e : Aux) (pad : Pads) (mat : PublicTable) (world : World)
    (tree : Wire.Program b R) (past : List Frame) (w : View)
    (ok : Wire.WithinWire r t tree) (room : past.length + t ≤ cap)
    (subset : w.length ≤ past.length) :
    Funded p cap (allowance p r t)
      (client a col f d emit (freeze world (lowerX e pad mat (Wire.lowerProgram tree))) past w) := by
  induction tree generalizing r t past w with
  | stop => exact .abort _
  | submit msg s => exact .send _ _ (by unfold allowance; omega)
  | see bs lab next ih =>
    simp only [Wire.lowerProgram,lowerX,freeze,client]
    exact .see _ _ _ _ fun j => ih j _ _ (ok j) room subset
  | read op next ih =>
    cases r with
    | zero => exact False.elim (Nat.lt_irrefl _ ok.1)
    | succ r =>
      have step : allowance p (r+1) t = p.outside + allowance p r t := by
        unfold allowance; rw [Nat.succ_mul]; omega
      simp only [step,Wire.lowerProgram,lowerX,freeze,client,setupFree]
      exact .outside _ _ _ _ _ _ _ _ (by omega) (ih _ _ ok.2 room subset)
  | attempt msg next ih =>
    cases t with
    | zero => exact False.elim (Nat.lt_irrefl _ ok.1)
    | succ t =>
      have step : allowance p r (t+1) = p.attempt + allowance p r t := by
        unfold allowance; rw [Nat.succ_mul]; omega
      simp only [step,Wire.lowerProgram,lowerX,freeze,client]
      refine .sample _ _ (fun z v => ih _ _ _ (ok.2 _) ?_ ?_)
      · rw [List.length_cons]; omega
      · rw [List.length_cons]
        exact Nat.le_trans (updateLength _ _ _) (Nat.succ_le_succ subset)

variable (aux : X → Aux) (g : Wire.Strategy b R r t)
variable (z : X × Pads × Context) (a : Matrix) (col : Relation)

def decisionClient (game : Case b R (3*r+1) t) (a : Matrix) (col : Relation) :
    QuantumForgery.Client b R Check :=
  let pub := Ordinary.compress col
  let d := game.digest a pub
  client a col game.expand d (localCheck a game.expand d pub) (game.strategy a pub) [] []

theorem decisionScore (game : Case b R (3*r+1) t) :
    fullScore game a col = avg tables.xs fun h =>
      QuantumForgery.eval some h (decisionClient game a col) (game.start a (Ordinary.compress col)) := rfl

theorem bothClients :
    let game := environment aux (Wire.compileWire g) z
    Funded p t (allowance p r t) (decisionClient game a col) ∧
    Funded p t (allowance p r t) (QuantumTarget.reader game a col) := by
  let mat := ClassicalStep.put z.2.2.2.1 z.2.2.1 a
  have bound (pub : Ordinary.Public) (u : Relation) {V : Type} (emit : Emit V) :
      let game := environment aux (Wire.compileWire g) z
      Funded p t (allowance p r t) (client a u game.expand (game.digest a pub) emit
        (game.strategy a pub) [] []) :=
    perPath p t a u _ _ emit (aux z.1) z.2.1 mat z.2.2.2.2 _ [] []
      (g.cap (Wire.publicBytes z.2.2.1 pub)) (by simp) (by simp)
  exact ⟨bound (Ordinary.compress col) col _,
         bound (Ordinary.compress (Forgery.neg col)) (Forgery.neg col) _⟩

#print axioms setupFree
#print axioms perPath
#print axioms decisionScore
#print axioms bothClients
end
end LatticePost.Resources
