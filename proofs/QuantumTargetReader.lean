import QuantumTarget

/-! Forward the existing client through a different output map. No
    measurement, extra oracle read, signing request or replay is inserted. -/
namespace LatticePost.QuantumTarget
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n k : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
variable (a : Matrix) (col : Relation) (f : Expand) (d : DigestFn)

def emit : Emit (Option Offer) := fun past w m s =>
  (QuantumForgery.forward a (Ordinary.compress (Forgery.neg col)) f d past w m s).map fun z => offer a col f (d z.1) z.2

omit [LinearOrder R] [OrderedRing R] in
theorem finalValue (base : Oracle) (mass : R) (past : Issued Frame) (w : View)
    (m : Frame) (s : Signature) :
    value base mass (ordinary a (Ordinary.compress (Forgery.neg col)) f d (QuantumForgery.forward a (Ordinary.compress (Forgery.neg col)) f d past w m s)) =
    value base mass (judge a col f (emit a col f d past w m s)) := by
  unfold emit
  cases QuantumForgery.forward a (Ordinary.compress (Forgery.neg col)) f d past w m s with
  | none => rfl
  | some z =>
    rcases z with ⟨msg,sig⟩
    simp only [ordinary,Option.map_some,judge,value,winValue,decide_eq_true_eq,iffPass]

theorem scoreEq (tree : SearchQ b R) (past : Issued Frame) (w : View)
    (base : Oracle) (u : I → R) :
    QuantumForgery.eval (ordinary a (Ordinary.compress (Forgery.neg col)) f d) base
        (client a (Forgery.neg col) f d (QuantumForgery.forward a (Ordinary.compress (Forgery.neg col)) f d) tree past w) u =
    QuantumForgery.eval (judge a col f) base
        (client a (Forgery.neg col) f d (emit a col f d) tree past w) u := by
  induction tree generalizing past w u with
  | stop => rfl
  | submit m s => exact finalValue _ _ _ _ _ _ _ _ _ _
  | read r next ih => rw [client,client,QuantumForgery.eval,QuantumForgery.eval]; exact ih _ _ _
  | see bs lab next ih => simp only [client,QuantumForgery.eval,ih]
  | attempt m next ih => simp only [client,QuantumForgery.eval,ih]

variable {q t : Nat} (g : Case b R q t)

def reader (a : Matrix) (col : Relation) : Client b R (Option Offer) :=
  let u := Forgery.neg col
  let p := Ordinary.compress u
  let dig := g.digest a p
  client a u g.expand dig (emit a col g.expand dig) (g.strategy a p) [] []

theorem readerBound (a : Matrix) (col : Relation) :
    Limited q t (reader g a col) :=
  clientBound _ _ _ _ _ _ (g.budget _ _) _ _

def score (a : Matrix) (col : Relation) : R :=
  let p := Ordinary.compress (Forgery.neg col)
  avg tables.xs fun base =>
    QuantumForgery.eval (judge a col g.expand) base (reader g a col) (g.start a p)

theorem pointwise (a : Matrix) (col : Relation) :
    passScore g a (Forgery.neg col) = score g a col :=
  congrArg (avg tables.xs) (funext fun _ => scoreEq _ _ _ _ _ _ _ _ _)

theorem uniformPass : uniform (passScore g) = uniform (score g) := by
  apply congrArg (avg setups.xs)
  funext a
  have h := permSum (permute Forgery.neg Forgery.neg Forgery.negNeg Forgery.negNeg
    Ordinary.columns.xs Ordinary.columns.once Ordinary.columns.all) (passScore g a)
  have same : sum Ordinary.columns.xs (score g a) = sum Ordinary.columns.xs (passScore g a) := by
    simp only [sum,List.map_map,Function.comp_def,pointwise] at h
    exact h
  unfold avg
  rw [same]

theorem split :
    uniform (fullScore g) = uniform (score g) + uniform (pairScore g) := by
  rw [← uniformPass]
  unfold uniform
  rw [← avgAdd]
  apply congrArg (avg setups.xs)
  funext a
  rw [← avgAdd]
  exact congrArg (avg Ordinary.columns.xs) (funext (fullSplit g a))

#print axioms finalValue
#print axioms scoreEq
#print axioms readerBound
#print axioms pointwise
#print axioms uniformPass
#print axioms split
end
end LatticePost.QuantumTarget
