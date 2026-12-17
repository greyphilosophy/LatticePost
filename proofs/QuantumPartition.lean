import QuantumReader

/-! Partition every winning submission using its issued verification points.
    Only the colliding branch checks the locally overridden verifier. -/
namespace LatticePost.QuantumForgery
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n k : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

abbrev Submission := Option (Frame × Signature)
abbrev Evidence := Option (Frame × Frame × Check)

variable (a : Matrix) (p : Ordinary.Public) (f : Expand) (d : DigestFn)

def forward : Emit Submission := fun past _ m s =>
  match matchDigest d (atCommitment past (commitment a p f s)) m with
  | some _ => none
  | none => if inBox (Wide.width m.idx) (lo m) s.2.1 then some (m,s) else none

def ordinary : Submission → Option Check
  | none => none
  | some (m,s) => some ⟨Ordinary.checkPoint a p f (d m) s, fun v =>
      decide (Forgery.ResponseBound s.2.1 ∧ (digits 1536).xs.countP s.2.2 ≤ 55 ∧ s.1 = v)⟩

omit [LinearOrder R] [OrderedRing R] in
/-- Agreement with the original ordinary verifier at the same digest,
    independently of the chosen message representation. -/
theorem ordinaryEq (m : Frame) (s : Signature) (h : Oracle) (weight : R)
    (old : Forgery.Frame) (g : Forgery.DigestFn) (eq : g old = d m) :
    value h weight (ordinary a p f d (some (m,s))) =
      if Ordinary.verify a p f g h (some (old,s)) then weight else 0 := by
  rw [Ordinary.verify,eq]
  rfl

def witness : Emit Evidence := fun past w m s =>
  (matchDigest d (atCommitment past (commitment a p f s)) m).map fun old => (old,m,localCheck a f d p past w m s)

def collision : Evidence → Option Check
  | none => none
  | some (old,m,c) => if old ≠ m ∧ d old = d m then some c else none

/-- Only actual releases can change a point. Other commitments for the
    same signed message remain eligible for ordinary forwarding. -/
def Covered (past : Issued Frame) (base h : Oracle) : Prop :=
  ∀ x : Input, (∀ m ∈ atCommitment past x.2, d m ≠ x.1) → h x = base x

theorem proposalPoint (t : Relation) (m : Frame) (z : Wide.Bundle) (v : Seeds)
    (x : Input) (s : Signature) (ok : propose a t f (request d m) z v = some (x,s)) :
    Ordinary.checkPoint a (Ordinary.compress t) f (d m) s = x := by
  unfold propose simulator at ok
  split at ok
  · exact Audit.simulatedPoint _ _ _ _ _ _ _ _ ok
  · cases ok

theorem keepCovered (t : Relation) (past : Issued Frame) (m : Frame)
    (w : View) (base : Oracle) (safe : Covered d past base (viewed w base))
    (z : Wide.Bundle) (v : Seeds) :
    let o := propose a t f (request d m) z v
    Covered d (record a (Ordinary.compress t) f past m (o.map Prod.snd))
      base (viewed (update w v o) base) := by
  dsimp only
  cases h : propose a t f (request d m) z v with
  | none => exact safe
  | some kv =>
    rcases kv with ⟨x,s⟩
    have eq := proposalPoint a f d t m z v x s h
    subst x
    intro probe outside
    have miss : probe ≠ Ordinary.checkPoint a (Ordinary.compress t) f (d m) s := by
      intro hit
      subst probe
      exact outside m ((atCommitment_iff _ _ _).mpr (by rw [Option.map_some,record]; exact List.Mem.head _)) rfl
    have old := safe probe (fun n mem => outside n ((atCommitment_iff _ _ _).mpr
      (List.mem_cons_of_mem _ ((atCommitment_iff _ _ _).mp mem))))
    simp only [viewed,update,answer,if_neg miss] at old ⊢
    exact old

omit [LinearOrder R] [OrderedRing R] in
theorem lastSplit (past : Issued Frame) (w : View) (m : Frame) (s : Signature)
    (base : Oracle) (safe : Covered d past base (viewed w base)) (weight : R) :
    value base weight (some (localCheck a f d p past w m s)) =
    value base weight (ordinary a p f d (forward a p f d past w m s)) +
    value base weight (collision d (witness a p f d past w m s)) := by
  change winValue (lpCheck a p f d past m s) (viewed w base) weight = _
  cases e : matchDigest d (atCommitment past (commitment a p f s)) m with
  | some old =>
    have mem := List.mem_of_find?_eq_some e
    have found := List.find?_some e
    have digest : d old = d m := of_decide_eq_true found
    by_cases different : old ≠ m
    · simp only [forward,witness,e,ordinary,value,Option.map_some,collision,
        if_pos (And.intro different digest),Semiring.add_comm (0:R),Semiring.add_zero]
      rfl
    · have present : m ∈ atCommitment past (commitment a p f s) := (Classical.byContradiction different : old = m) ▸ mem
      simp [forward,witness,e,ordinary,value,collision,different,winValue,lpCheck,Win,present,Semiring.add_zero]
  | none =>
    have outside : ∀ old ∈ atCommitment past (commitment a p f s), d old ≠ d m := by
      intro old mem eq
      exact List.find?_eq_none.mp e old mem (decide_eq_true eq)
    have fresh : m ∉ atCommitment past (commitment a p f s) := fun mem => outside m mem rfl
    have same := safe (Ordinary.checkPoint a p f (d m) s) outside
    by_cases box : inBox (Wide.width m.idx) (lo m) s.2.1 <;>
      simp [forward,witness,e,ordinary,value,collision,winValue,lpCheck,Win,
        fresh,box,same,Semiring.add_zero]

theorem splitScore (t : Relation) (eq : p = Ordinary.compress t) (tree : SearchQ b R) (past : Issued Frame)
    (w : View) (base : Oracle) (safe : Covered d past base (viewed w base)) (u : I → R) :
    eval some base (client a t f d (localCheck a f d p) tree past w) u =
    eval (ordinary a p f d) base (client a t f d (forward a p f d) tree past w) u +
    eval (collision d) base (client a t f d (witness a p f d) tree past w) u := by
  subst p
  induction tree generalizing past w u with
  | stop => simp only [client,eval,Semiring.add_zero]
  | submit m s =>
    simp only [client,eval]
    exact lastSplit a (Ordinary.compress t) f d past w m s base safe _
  | read r next ih => simp only [client,eval]; exact ih _ _ safe _
  | see bs lab next ih =>
    simp only [client,eval,← sumAdd]
    apply congrArg (sum bs.xs)
    funext j
    exact ih j _ _ safe _
  | attempt m next ih =>
    simp only [client,eval,← avgAdd]
    apply congrArg (avg Wide.bundles.xs)
    funext z
    apply congrArg (avg seeds.xs)
    funext v
    exact ih _ _ _ (keepCovered a f d t past m w base safe z v) _

#print axioms ordinaryEq
#print axioms proposalPoint
#print axioms keepCovered
#print axioms lastSplit
#print axioms splitScore
end
end LatticePost.QuantumForgery
