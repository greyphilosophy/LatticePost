import ResourceViews

/-! The ordinary and seed-target readers need a membership test only.
    The existing override index already contains precisely those points. -/
namespace LatticePost.Resources
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast

variable (d : DigestFn) (past : Issued Frame) (w : View)
def synced :=
  past.map (fun v => (d v.1,v.2)) = w.map Prod.fst

theorem startSynced : synced d [] [] := rfl

theorem pushSynced (a : Matrix) (t : Relation) (f : Expand) (msg : Frame)
    (z : Wide.Bundle) (v : Seeds) (ok : synced d past w) :
    let o := propose a t f (request d msg) z v
    synced d (record a (Ordinary.compress t) f past msg (o.map Prod.snd)) (update w v o) := by
  dsimp only
  cases h : propose a t f (request d msg) z v with
  | none => exact ok
  | some pair =>
    rcases pair with ⟨x,s⟩
    have eq := proposalPoint a f d t msg z v x s h
    subst x
    unfold synced at *
    simp only [Option.map_some,record,update,List.map_cons,ok]
    rfl

theorem absent (x : Input) :
    get (Wire.challengeBytes x) (pack w) = none ↔ x ∉ w.map Prod.fst := by
  have empty (xs : List Byte) : get xs .empty = none := by
    induction xs <;> simp_all [get,child]
  induction w with
  | nil => simp [pack,empty]
  | cons kv w ih =>
    rcases kv with ⟨k,z⟩
    rw [pack,getInsert _ _ _ _ (by rw [Wire.challengeSize,Wire.challengeSize])]
    by_cases e : x = k
    · subst x; simp
    · simp [keyEq,e,Ne.symm e,ih]

theorem miss (msg : Frame) (c : Digits) (ok : synced d past w) :
    matchDigest d (atCommitment past c) msg = none ↔
    get (Wire.challengeBytes (d msg,c)) (pack w) = none := by
  rw [absent,← ok,matchDigest,List.find?_eq_none]
  constructor
  · intro none mem
    obtain ⟨⟨n,k⟩,h,eq⟩ := List.mem_map.mp mem
    have first : d n = d msg := congrArg Prod.fst eq
    have last : k = c := congrArg Prod.snd eq
    subst k
    exact none n ((atCommitment_iff _ _ _).mpr h) (decide_eq_true first)
  · intro no n mem yes
    have eq : d n = d msg := of_decide_eq_true yes
    exact no (List.mem_map.mpr ⟨(n,c),(atCommitment_iff _ _ _).mp mem,Prod.ext eq rfl⟩)

#print axioms startSynced
#print axioms pushSynced
#print axioms absent
#print axioms miss
end
end LatticePost.Resources
