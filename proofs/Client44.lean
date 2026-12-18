import Game44

/-! The client has a read-only challenge oracle. It computes proposed
    signing replies locally and uses a private log to route reads. -/
namespace LatticePost.Sign44.Security
open Lean.Grind PointMass Classical Hidden Coherent
open Adaptive (avg avgAdd avgSub avgConst avgLe avgSwap avgMul)
noncomputable section
set_option exponentiation.threshold 48000
attribute [local instance] Semiring.natCast
variable {R I : Type} {n : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

variable (ctx : Context)

def route (past : Log) (r : Reader b R) : Reader b R where
  mix := r.mix
  undo := r.undo
  address := r.address
  respond z := {
    perm i := (r.respond (answer ctx past (r.address i) z)).perm i
    twice := by intro i; rw [(r.respond _).fixed i,Call.twice]
    fixed := by intro i; exact (r.respond _).fixed i }

theorem routeEq (past : Log) (r : Reader b R) (base : Oracle) :
    Coherent.gate (route ctx past r) base = Coherent.gate r (viewed ctx past base) := rfl

def propose (t : Full) (m : Payload) (z : Bundle) (v : Seeds) :=
  let req := askFor ctx m
  simulator req.lo (post ctx.a t ctx.f req.mu) (tape (w := width req.idx) (z req.idx) v)

theorem proposalPoint (t : Full) (ht : canonical t) (eq : ctx.pub = compress t)
    (m : Payload) (z : Bundle) (v : Seeds) (x : Input) (s : Signature)
    (h : propose ctx t m z v = some (x,s)) :
    s.1 = v ∧ address ctx (issued m s) = x ∧ allowed s := by
  unfold propose simulator at h
  dsimp only at h
  split at h
  · have rep := postPoint _ t ht _ _ _ _ _ _ h
    unfold address
    rw [eq]
    change s.1 = v ∧ (_, publicPoint _ _ (ctx.f s.1) s) = x ∧ allowed s
    rw [rep.1]
    exact ⟨rfl,rep.2⟩
  · contradiction

theorem viewedCons (past : Log) (base : Oracle) (e : Entry) :
    viewed ctx (e::past) base =
      ClassicalStep.put (viewed ctx past base) (address ctx e) e.sig.1 := by
  funext x
  by_cases hx : x = address ctx e
  · simp [viewed,answer,latest,ClassicalStep.put,hx]
  · simp [viewed,answer,latest,ClassicalStep.put,hx,Ne.symm hx]

theorem step (t : Full) (ht : canonical t) (eq : ctx.pub = compress t)
    (past : Log) (base : Oracle) (good : valid past) (m : Payload) (z : Bundle) (v : Seeds) :
    let o := (propose ctx t m z v).map Prod.snd
    let next := record past m o
    simulated ctx.a t ctx.f (askFor ctx m) z v (viewed ctx past base) =
      (o,viewed ctx next base) ∧ valid next := by
  change commit v (viewed ctx past base) (propose ctx t m z v) = _ ∧ _
  cases h : propose ctx t m z v with
  | none => exact ⟨rfl,good⟩
  | some pair =>
    obtain ⟨x,s⟩ := pair
    obtain ⟨seed,pt,ok⟩ := proposalPoint ctx t ht eq m z v x s h
    constructor
    · simp only [commit,Option.map_some,record,viewedCons,pt]
      rw [show (issued m s).sig.1 = v from seed]
    · intro e he
      change e ∈ issued m s :: past at he
      rcases List.mem_cons.mp he with rfl|mem
      · exact ok
      · exact good _ mem

/-- Oracle access is read-only. No request for a signature or secret is
    available. Samples draw a fresh bundle and seed, independently. -/
inductive Client (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] : Type 1
  | stop
  | send (past : Log) (e : Entry)
  | read (r : Reader b R) (next : Client b R)
  | see {B : Type} {l : Nat} (bs : Space B l) (lab : I → B) (next : B → Client b R)
  | draw (next : Bundle → Seeds → Client b R)

def client (t : Full) : Search b R → Log → Client b R
  | .stop, _ => .stop
  | .submit e, past => .send past e
  | .read r next, past => .read (route ctx past r) (client t next past)
  | .see bs lab next, past => .see bs lab fun i => client t (next i) past
  | .attempt m next, past => .draw fun z v =>
      let o := (propose ctx t m z v).map Prod.snd
      client t (next o) (record past m o)

abbrev Judge := Log → Entry → Oracle → Prop
/-- A client can screen for a decodable packet before output. This keeps
    every scored frame in the public message domain, including when the
    expanded challenge table shares a byte interface with the digest. -/
def decodes (e : Entry) := Recall44.decode e.packet = some e.body
def plain : Judge := fun _ e base => decodes e ∧ accepts ctx base e
def digestEvent : Judge := fun past e _ => decodes e ∧ collision ctx past e
def matrixEvent : Judge := fun past e _ => decodes e ∧ shortRelation ctx.a (vector ctx past e)

def eval (judge : Judge) (base : Oracle) : Client b R → (I → R) → R
  | .stop, _ => 0
  | .send past e, u => value (judge past e base) (energy (coords b) u)
  | .read r next, u => eval judge base next ((Coherent.gate r base).act u)
  | .see bs lab next, u => sum bs.xs fun j => eval judge base (next j) (part lab j u)
  | .draw next, u => avg bundles.xs fun z => avg seeds.xs fun v => eval judge base (next z v) u

private theorem union {P Q S T : Prop} (imp : P → Q ∨ S ∨ T) {w : R} (pos : 0 ≤ w) :
    value P w ≤ value Q w + value S w + value T w := by
  unfold value
  by_cases h : P
  · rw [if_pos h]
    rcases imp h with ok|ok|ok <;> rw [if_pos ok] <;> split <;> split <;> grind
  · rw [if_neg h]; split <;> split <;> split <;> grind

theorem partition (t : Full) (ht : canonical t) (eq : ctx.pub = compress t)
    (tree : Search b R) (past : Log) (good : valid past) (base : Oracle) (u : I → R) :
    game ctx (simulated ctx.a t ctx.f) tree past (viewed ctx past base) u ≤
    eval (plain ctx) base (client ctx t tree past) u +
    eval (digestEvent ctx) base (client ctx t tree past) u +
    eval (matrixEvent ctx) base (client ctx t tree past) u := by
  induction tree generalizing past u with
  | stop => simp [game,client,eval,Semiring.add_zero,Preorder.le_refl]
  | submit e =>
    simp only [game,client,eval,plain,digestEvent,matrixEvent]
    apply union _ (positiveEnergy b u)
    intro won
    have body : decodes e := won.1.2.1
    rcases splitWin ctx past base e good won with h|h|h
    · exact Or.inl ⟨body,h⟩
    · exact Or.inr (Or.inl ⟨body,h⟩)
    · exact Or.inr (Or.inr ⟨body,h⟩)
  | read r next ih =>
    rw [game,client,eval,eval,eval,routeEq]
    exact ih _ good _
  | see bs lab next ih =>
    rw [game,client,eval,eval,eval,← sumAdd,← sumAdd]
    exact sumLe _ fun j => ih j _ good _
  | attempt m next ih =>
    rw [game,client,eval,eval,eval,← avgAdd,← avgAdd]
    apply avgLe; intro z
    rw [← avgAdd,← avgAdd]
    apply avgLe; intro v
    have h := step ctx t ht eq past base good m z v
    dsimp only at h ⊢
    rw [h.1]
    exact ih _ _ h.2 _

def atClient (t : Full) (tree : Search b R) (u : I → R) (judge : Judge) :=
  avg tables.xs fun base => eval judge base (client ctx t tree []) u

def score (plan : Plan b R) (a : Matrix) (t : Full) (judge : Context → Judge) :=
  let p := compress t
  let c := plan.ctx a p
  atClient c t (plan.strategy a p) (plan.start a p) (judge c)

theorem scoreBound (plan : Plan b R) (a : Matrix) (t : Full) (ht : canonical t) :
    idealAt plan a t ≤ score plan a t plain + score plan a t digestEvent +
      score plan a t matrixEvent := by
  unfold idealAt score scoreAt atClient
  dsimp only
  rw [← avgAdd,← avgAdd]
  apply avgLe; intro h
  exact partition (plan.ctx a (compress t)) t ht rfl _ [] (by simp [valid]) h _

#print axioms routeEq
#print axioms proposalPoint
#print axioms step
#print axioms partition
#print axioms scoreBound
end
end LatticePost.Sign44.Security
