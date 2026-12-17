import Target

/-!
A classical strategy submits just a profile and a mathematical signature.
The game recovers the frame itself. It records every signing request,
including a request whose final attempt failed.
-/
namespace LatticePost.Forgery
open ClassicalGame PointMass Transform Bounds
open Classical
noncomputable section
set_option exponentiation.threshold 30000

/-- An injectively framed payload in symbol coordinates. -/
structure Frame where
  profile : Profile
  symbols : Vector
  valid : ∀ i, 0 ≤ symbols i ∧ symbols i < 2 * half profile

abbrev DigestFn := Frame → Digest
abbrev Submission := Profile × Signature

def request (d : DigestFn) (m : Frame) : Request :=
  ⟨m.profile,fun i => origin m.profile (m.symbols i),d m⟩

def decode (b : Profile) (z : Vector) : Option Frame :=
  if h : ∀ i, z i ≠ 0 ∧ 0 ≤ symbol b (z i) ∧ symbol b (z i) < 2 * half b then
    some ⟨b,fun i => symbol b (z i),fun i => (h i).2⟩
  else none

theorem decodeBox (m : Frame) (z : Vector)
    (h : ∀ i, origin m.profile (m.symbols i) ≤ z i ∧
      z i < origin m.profile (m.symbols i) + (width m.profile : Int)) :
    decode m.profile z = some m := by
  have e := fun i => recoverSymbol _ _ _ (m.valid i) (h i)
  have ok : ∀ i, z i ≠ 0 ∧ 0 ≤ symbol m.profile (z i) ∧ symbol m.profile (z i) < 2 * half m.profile := by
    intro i
    rw [(e i).2.2.2]
    exact ⟨(e i).1,m.valid i⟩
  rw [decode,dif_pos ok]
  have es : (fun i => symbol m.profile (z i)) = m.symbols := funext fun i => (e i).2.2.2
  congr

theorem decodedBox (b : Profile) (z : Vector) (m : Frame) (h : decode b z = some m) :
    m.profile = b ∧ ∀ i, origin b (m.symbols i) ≤ z i ∧
      z i < origin b (m.symbols i) + (width b : Int) := by
  unfold decode at h
  split at h
  · rename_i hz
    cases h
    refine ⟨rfl,?_⟩
    intro i
    have hi := hz i
    cases b <;> simp only [origin,symbol,width,half] at hi ⊢ <;>
      split at hi <;> split <;> (try split) <;> omega
  · contradiction

-- Keep reduction of 1280 coordinate checks out of client unification.
attribute [local irreducible] decode

/-- The final seed comparison uses the reply of the current oracle. -/
def Win (past : List Frame) (m : Frame) (s : Signature) (v : Seeds) : Prop :=
  m ∉ past ∧ ResponseBound s.2.1 ∧
  (digits 1536).xs.countP s.2.2 ≤ 55 ∧ s.1 = v

def matching (d : DigestFn) (past : List Frame) (mu : Digest) :=
  past.find? (fun m => decide (d m = mu))

def Collision (d : DigestFn) (pair : Frame × Frame) : Prop :=
  pair.1 ≠ pair.2 ∧ d pair.1 = d pair.2

/-- Both reductions run the same strategy. On a win they return either
    two distinct frames or a candidate self-target tuple. -/
abbrev Evidence := Sum (Frame × Frame) Answer

def evidence (a : Matrix) (t : Relation) (f : Expand) (d : DigestFn)
    (past : List Frame) (m : Frame) (s : Signature) : Evidence :=
  match matching d past (d m) with
  | some old => .inl (old,m)
  | none => .inr (answer a t f (d m) s)

inductive Event where
  | forgery
  | collision
  | target (b : Relation) (base : Oracle)

/-- Only the target game's scoring predicate sees the original table. -/
def judge (a : Matrix) (f : Expand) (d : DigestFn) : Event → Evidence → Bool
  | .forgery, _ => true
  | .collision, .inl pair => decide (Collision d pair)
  | .target b base, .inr out => decide (Target a b f base out)
  | _, _ => false

def grade (a : Matrix) (t : Relation) (f : Expand) (d : DigestFn) (e : Event)
    (past : List Frame) (m : Frame) (s : Signature) (v : Seeds) : Bool :=
  if Win past m s v then judge a f d e (evidence a t f d past m s) else false

theorem gradeForgery (a : Matrix) (t : Relation) (f : Expand) (d : DigestFn)
    (past : List Frame) (m : Frame) (s : Signature) (v : Seeds) :
    grade a t f d .forgery past m s v = true ↔ Win past m s v := by
  unfold grade
  split <;> simp_all [judge]

inductive Search where
  | stop
  | submit (out : Submission)
  | query (x : Input) (next : Seeds → Search)
  | sign (m : Frame) (next : Nat → Option Signature → Search)

def Budget : Search → Nat → Nat → Prop
  | .stop, _, _ => True
  | .submit _, _, _ => True
  | .query _ k, q, s => 0 < q ∧ ∀ v, Budget (k v) (q-1) s
  | .sign _ k, q, s => 0 < s ∧ ∀ i v, Budget (k i v) q (s-1)

def finish (a : Matrix) (t : Relation) (f : Expand) (d : DigestFn) (e : Event)
    (past : List Frame) (out : Submission) (decoded : Option Frame) : Client :=
  match decoded with
  | none => .stop false
  | some m => .query (point a t f (d m) out.2) fun v =>
    .stop (grade a t f d e past m out.2 v)

def client (a : Matrix) (t : Relation) (f : Expand) (d : DigestFn) (e : Event) :
    List Frame → Search → Client
  | _, .stop => .stop false
  | past, .submit out => finish a t f d e past out (decode out.1 out.2.2.1)
  | past, .query x k => .query x fun v => client a t f d e past (k v)
  | past, .sign m k => .request (request d m) fun i v => client a t f d e (m::past) (k i v)

private theorem finishBudget (a : Matrix) (t : Relation) (f : Expand) (d : DigestFn)
    (e : Event) (past : List Frame) (out : Submission) (decoded : Option Frame) (q s : Nat) :
    Within (finish a t f d e past out decoded) (q+1) s := by
  cases decoded with
  | none => exact True.intro
  | some m => rw [finish,Within]; exact ⟨by omega,fun _ => True.intro⟩

theorem budgetClient (a : Matrix) (t : Relation) (f : Expand) (d : DigestFn)
    (e : Event) (past : List Frame) (p : Search) (q s : Nat) (h : Budget p q s) :
    Within (client a t f d e past p) (q+1) s := by
  induction p generalizing past q s with
  | stop => exact True.intro
  | submit out => rw [client]; exact finishBudget a t f d e past out (decode out.1 out.2.2.1) q s
  | query x k ih =>
    rw [Budget] at h
    rw [client,Within,show q+1-1 = q-1+1 by omega]
    exact ⟨by omega,fun v => ih v _ _ _ (h.2 v)⟩
  | sign m k ih =>
    rw [Budget] at h
    rw [client,Within]
    exact ⟨h.1,fun i v => ih i v _ _ _ (h.2 i v)⟩

/-- All auxiliary functions and strategy coins are fixed independently of
    the MLWE input, oracle and signing draws. The digest function includes
    the public prefix, fixed across the frames of one run. -/
structure Game (qH qS : Nat) where
  challenge : Expand
  digest : Matrix → Relation → DigestFn
  strategy : Matrix → Relation → Search
  budget : ∀ a t, Budget (strategy a t) qH qS

#print axioms decodeBox
#print axioms decodedBox
#print axioms gradeForgery
#print axioms budgetClient

end
end LatticePost.Forgery
