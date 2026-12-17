import QuantumForgeryGame

/-! A read-only quantum client. Local trial coins and the latest override
    at each address are private. There is no signing interface. -/
namespace LatticePost.QuantumForgery
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n k : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

abbrev View := List (Input × Seeds)

def answer : View → Input → Seeds → Seeds
  | [], _, z => z
  | (x,v)::w, y, z => if y = x then v else answer w y z

def viewed (w : View) (h : Oracle) : Oracle := fun x => answer w x (h x)

/-- The action is controlled by the address, without measuring it. -/
def route (r : Reader b R) (w : View) : Reader b R where
  mix := r.mix
  undo := r.undo
  address := r.address
  respond z := {
    perm i := (r.respond (answer w (r.address i) z)).perm i
    twice := by intro i; rw [(r.respond _).fixed i,Call.twice]
    fixed := by intro i; exact (r.respond _).fixed i }

theorem routeEq (r : Reader b R) (w : View) (h : Oracle) :
    Adaptive.gate (route r w) h = Adaptive.gate r (viewed w h) := rfl

def propose (a : Matrix) (t : Relation) (f : Expand) (m : Wide.Msg)
    (z : Wide.Bundle) (v : Seeds) :=
  simulator m.lo (post a (Recovery.full t) f m.mu)
    (tape (w := Wide.width m.idx) (z m.idx) v)

abbrev Proposal := Option (Input × Signature)

def update (w : View) (v : Seeds) : Proposal → View
  | none => w
  | some (x,_) => (x,v)::w

theorem updateLength (w : View) (v : Seeds) (o : Proposal) :
    (update w v o).length ≤ w.length + 1 := by cases o <;> simp [update]

theorem updateSubset (a : Matrix) (p : Ordinary.Public) (f : Expand)
    (past : Issued Frame) (m : Frame) (w : View) (v : Seeds) (o : Proposal)
    (le : w.length ≤ past.length) :
    (update w v o).length ≤ (record a p f past m (o.map Prod.snd)).length := by
  cases o <;> simp [update,record,le]

theorem updateEq (w : View) (v : Seeds) (o : Proposal) (base : Oracle) :
    commit v (viewed w base) o = (o.map Prod.snd,viewed (update w v o) base) := by
  cases o <;> rfl

variable {O : Type}

inductive Client (b : Space I n) (R O : Type) [Field R] [LinearOrder R] [OrderedRing R] : Type 1
  | abort
  | send (o : O)
  | read (r : Reader b R) (next : Client b R O)
  | see {B : Type} {l : Nat} (bs : Space B l) (lab : I → B) (next : B → Client b R O)
  | sample (next : Wide.Bundle → Seeds → Client b R O)

def Limited : Nat → Nat → Client b R O → Prop
  | _, _, .abort => True
  | q, _, .send _ => 0 < q
  | q, t, .read _ next => 0 < q ∧ Limited (q-1) t next
  | q, t, .see _ _ next => ∀ j, Limited q t (next j)
  | q, t, .sample next => 0 < t ∧ ∀ z v, Limited q (t-1) (next z v)

def value (base : Oracle) (weight : R) : Option Check → R
  | none => 0
  | some c => winValue c base weight

def eval (judge : O → Option Check) (base : Oracle) : Client b R O → (I → R) → R
  | .abort, _ => 0
  | .send o, u => value base (energy (coords b) u) (judge o)
  | .read r next, u => eval judge base next ((Adaptive.gate r base).act u)
  | .see bs lab next, u => sum bs.xs fun j => eval judge base (next j) (part lab j u)
  | .sample next, u => avg Wide.bundles.xs fun z => avg seeds.xs fun v =>
      eval judge base (next z v) u

abbrev Emit (O : Type) := Issued Frame → View → Frame → Signature → O

variable (a : Matrix) (t : Relation) (f : Expand) (d : DigestFn)

def client (emit : Emit O) : SearchQ b R → Issued Frame → View → Client b R O
  | .stop, _, _ => .abort
  | .submit m s, past, w => .send (emit past w m s)
  | .read r next, past, w => .read (route r w) (client emit next past w)
  | .see bs lab next, past, w => .see bs lab fun j => client emit (next j) past w
  | .attempt m next, past, w => .sample fun z v =>
      let o := propose a t f (request d m) z v
      client emit (next (o.map Prod.snd))
        (record a (Ordinary.compress t) f past m (o.map Prod.snd)) (update w v o)

theorem clientBound {q n : Nat} (emit : Emit O) (tree : SearchQ b R)
    (fit : Within q n tree) (past : Issued Frame) (w : View) :
    Limited q n (client a t f d emit tree past w) := by
  induction tree generalizing q n past w with
  | stop => rw [client,Limited]; trivial
  | submit m s => rw [client,Limited]; exact fit
  | read r next ih =>
    rw [client,Limited]
    rw [Within] at fit
    exact ⟨fit.1,ih fit.2 _ _⟩
  | see bs lab next ih =>
    rw [client,Limited]
    rw [Within] at fit
    exact fun j => ih j (fit j) _ _
  | attempt m next ih =>
    rw [client,Limited]
    rw [Within] at fit
    exact ⟨fit.1,fun _ _ => ih _ (fit.2 _) _ _⟩

def localCheck (p : Ordinary.Public) : Emit Check := fun past w m s =>
  let c := lpCheck a p f d past m s
  ⟨c.input,fun z => c.accept (answer w c.input z)⟩

theorem clientEq (p : Ordinary.Public) (eq : p = Ordinary.compress t) (tree : SearchQ b R) (past : Issued Frame)
    (w : View) (base : Oracle) (u : I → R) :
    runQ a p f d (Wide.simulated a (Recovery.full t) f) tree past (viewed w base) u =
      eval some base (client a t f d (localCheck a f d p) tree past w) u := by
  subst p
  induction tree generalizing past w u with
  | stop => rw [client,eval,runQ]
  | submit m s => rw [client,eval,runQ]; rfl
  | read r next ih => rw [client,eval,runQ,routeEq,ih]
  | see bs lab next ih =>
    rw [client,eval,runQ]
    apply congrArg (sum bs.xs)
    funext j
    exact ih j _ _ _
  | attempt m next ih =>
    rw [client,eval,runQ]
    apply congrArg (avg Wide.bundles.xs)
    funext z
    apply congrArg (avg seeds.xs)
    funext v
    simp only [Wide.simulated,updateEq]
    exact ih _ _ _ _

#print axioms routeEq
#print axioms updateLength
#print axioms updateSubset
#print axioms updateEq
#print axioms clientBound
#print axioms clientEq
end
end LatticePost.QuantumForgery
