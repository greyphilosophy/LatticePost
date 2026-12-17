import StrongComparison

/-! Strong freshness is exactly exclusion of the previously delivered
    (profile byte, canonical packet) pairs. A failed attempt adds no pair. -/
namespace LatticePost.Strong
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

open Wire

def packet (pair : Payload × Signature) := (code pair.1.idx, packSig pair.2)
variable (a : Matrix) (rho : Seed) (pub : Ordinary.Public) (src : Source)

theorem canonical (pair : Payload × Signature) (ok : wins a rho pub src [] pair.1 pair.2) :
    submission (packet pair).1 (packet pair).2 = some pair :=
  (submissionIff _ _ _ _).mpr ⟨rfl,⟨ok.2.2.1,ok.2.2.2.1⟩,rfl,ok.2.1⟩

theorem newPacket (past : History) (ok : valid a rho pub src past)
    (msg : Payload) (s : Signature) (win : wins a rho pub src [] msg s) :
    fresh a rho pub src past msg s ↔ packet (msg,s) ∉ past.map packet := by
  rw [packetFresh _ _ _ _ _ _ _ win]
  constructor
  · intro no mem
    obtain ⟨pair,inLog,same⟩ := List.mem_map.mp mem
    have h := canonical a rho pub src pair (ok pair inLog)
    rw [same] at h
    exact no pair inLog h
  · intro no pair inLog eq
    have h := canonical a rho pub src (msg,s) win
    have same : (msg,s) = pair := Option.some.inj (h.symm.trans eq)
    exact no (List.mem_map.mpr ⟨pair,inLog,congrArg packet same.symm⟩)

def strongPacket (past : History) (tag : Byte) (xs : List Byte) : Prop :=
  (tag,xs) ∉ past.map packet ∧ packetWin a rho pub src [] tag xs

theorem submit (sk : Witness) (past : History) (ok : valid a rho (publicKey sk a) src past)
    (tag : Byte) (xs : List Byte) (u : I → R) :
    run (b := b) a rho sk src (fresh a rho (publicKey sk a) src)
      (submitBytes tag xs) past u =
    killed (strongPacket a rho (publicKey sk a) src past tag xs) (energy (coords b) u) := by
  rw [submitBytes,strongPacket,propext (packetIff _ _ _ _ _ _ _)]
  cases e : submission tag xs with
  | none => simp [run,killed]
  | some pair =>
    rcases pair with ⟨msg,s⟩
    have p : packet (msg,s) = (tag,xs) := by
      obtain ⟨t,_,h,_⟩ := (submissionIff _ _ _ _).mp e
      exact Prod.ext t h
    rw [run]
    have eq : (∃ q t, some (msg,s) = some (q,t) ∧ wins a rho (publicKey sk a) src [] q t)
        ↔ wins a rho (publicKey sk a) src [] msg s := by
      constructor
      · rintro ⟨q,t,h,w⟩; cases h; exact w
      · exact fun w => ⟨msg,s,rfl,w⟩
    rw [propext eq,← p]
    by_cases w : wins a rho (publicKey sk a) src [] msg s
    · rw [propext (newPacket _ _ _ _ _ ok _ _ w),and_iff_left w]
    · simp [fresh,w]

#print axioms newPacket
#print axioms submit
end
end LatticePost.Strong
