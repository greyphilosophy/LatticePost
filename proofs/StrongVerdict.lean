import StrongStandard

/-! The strong game excludes exact replays of successful replies only.
    Split its terminal verdict into a new commitment or a short relation.
    The relation judge receives no public key, signature or hash function. -/
namespace LatticePost.Strong
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

open Wire
abbrev History := List (Payload × Signature)

def logReply (past : History) (msg : Payload) : Option Signature → History
  | none => past
  | some s => (msg,s)::past

variable (a : Matrix) (rho : Seed) (pub : Ordinary.Public) (src : Source)

def valid (past : History) : Prop :=
  ∀ pair ∈ past, wins a rho pub src [] pair.1 pair.2

def mark (pair : Payload × Signature) :=
  (pair.1,commitment a pub (rawExpand src) pair.2)

def fresh (past : History) (msg : Payload) (s : Signature) :=
  (msg,s) ∉ past ∧ wins a rho pub src [] msg s

def offer (past : History) (msg : Payload) (s : Signature) : Option Response :=
  let key := mark a pub src (msg,s)
  (past.find? (fun old => decide (mark a pub src old = key))).map (fun old => diff s.2.1 old.2.2.1)

def accepts : Option Response → Prop
  | none => False
  | some z => systematic a strongRadius z (completion a z)

theorem packetFresh (past : History) (msg : Payload) (s : Signature)
    (ok : wins a rho pub src [] msg s) :
    fresh a rho pub src past msg s ↔
      ∀ pair ∈ past, submission (code msg.idx) (packSig s) ≠ some pair := by
  have h := (submissionIff _ _ _ _).mpr
    ⟨rfl,⟨ok.2.2.1,ok.2.2.2.1⟩,rfl,ok.2.1⟩
  simp only [fresh,ok,and_true,h,ne_eq,Option.some.injEq]
  exact ⟨fun miss pair mem eq => miss (eq.symm ▸ mem),fun x mem => x _ mem rfl⟩

theorem newMessage (past : History) (msg : Payload) (s : Signature)
    (noneIssued : ∀ pair ∈ past, pair.1 ≠ msg) (ok : wins a rho pub src [] msg s) :
    wins a rho pub src (past.map (mark a pub src)) msg s := by
  refine ⟨?_,ok.2⟩
  intro h
  obtain ⟨pair,mem,eq⟩ := List.mem_map.mp ((atCommitment_iff _ _ _).mp h)
  exact noneIssued _ mem (congrArg Prod.fst eq)

theorem newPoint (past : History) (msg : Payload) (s : Signature)
    (h : wins a rho pub src (past.map (mark a pub src)) msg s) :
    fresh a rho pub src past msg s := by
  refine ⟨fun mem => h.1 ?_,⟨by simp [atCommitment],h.2⟩⟩
  exact (atCommitment_iff _ _ _).mpr (List.mem_map.mpr ⟨(msg,s),mem,rfl⟩)

theorem alternative (past : History) (msg : Payload) (s : Signature)
    (ok : valid a rho pub src past) (win : fresh a rho pub src past msg s) :
    wins a rho pub src (past.map (mark a pub src)) msg s ∨
    accepts a (offer a pub src past msg s) := by
  let key := mark a pub src (msg,s)
  let testMatch := fun old => decide (mark a pub src old = key)
  cases e : past.find? testMatch with
  | none =>
    refine .inl ⟨?_,win.2.2⟩
    intro h
    obtain ⟨pair,mem,eq⟩ := List.mem_map.mp ((atCommitment_iff _ _ _).mp h)
    exact List.find?_eq_none.mp e pair mem (decide_eq_true eq)
  | some pair =>
    right
    have mem := List.mem_of_find?_eq_some e
    have old := ok pair mem
    have found := List.find?_some e
    have eq : mark a pub src pair = key := of_decide_eq_true found
    change accepts a ((past.find? testMatch).map _)
    rw [e,Option.map_some,accepts]
    rcases pair with ⟨prev,t⟩
    have same : prev = msg := congrArg Prod.fst eq
    subst prev
    have point : commitment a pub (rawExpand src) t = commitment a pub (rawExpand src) s :=
      congrArg (fun z : Payload × Digits => z.2) eq
    have ne : s ≠ t := fun eq => win.1 (eq.symm ▸ mem)
    apply standard
    apply binding a pub (rawExpand src) (asFrame msg) s t win.2.2.1 old.2.1 ne _ point.symm
    have seed := win.2.2.2.2.2
    have seed' := old.2.2.2.2
    refine seed.trans (Eq.trans ?_ seed'.symm)
    exact congrArg (rawH src) (Prod.ext rfl point.symm)

#print axioms packetFresh
#print axioms newMessage
#print axioms newPoint
#print axioms alternative
end
end LatticePost.Strong
