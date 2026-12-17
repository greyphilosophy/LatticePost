import WireSignature

/-! Relate accepted attempts and signature-only submissions to the byte-query game. -/
namespace LatticePost.Wire
open Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

theorem boxBound (m : Frame) (z : Response) (box : inside m z) : Forgery.ResponseBound z := by
  intro k
  let w : Int := Wide.width m.idx
  let h : Int := Wide.halfRadix m.idx
  let j : Int := (m.word k).val
  have jw : j < 2*h := by have a := (m.word k).isLt; unfold j h; omega
  have pos : 0 ≤ w := by unfold w; omega
  have cap : h*w ≤ 524091 := by
    rw [Int.mul_comm]
    unfold w h
    have hh := (Wide.sizes m.idx).2.1
    rw [← Int.natCast_mul]
    omega
  have low := Int.mul_le_mul_of_nonneg_right (show -h ≤ j-h by unfold j; omega) pos
  rw [Int.neg_mul] at low
  have high := Int.mul_le_mul_of_nonneg_right (show j-h ≤ h-1 by omega) pos
  rw [Int.sub_mul h 1 w,Int.one_mul] at high
  have hz := box k
  change (j-h)*w + (if j-h ≥ 0 then 1 else 0) ≤ z k ∧
    z k < (j-h)*w + (if j-h ≥ 0 then 1 else 0) + w at hz
  split at hz <;> omega

theorem released (p : Payload) (a : Matrix) (sk : Secrets) (f : Expand) (mu : Digest)
    (d : Wide.Bundle) (v : Seeds) (s : Signature)
    (ok : (Wide.honest a sk f).check ⟨p.idx,lo (asFrame p),mu⟩ d v = some s) :
    allowed s ∧ inside (asFrame p) s.2.1 := by
  simp only [Wide.honest,ClassicalGame.check,after] at ok
  split at ok
  · rename_i box
    split at ok
    · rename_i passed
      cases ok
      exact ⟨⟨boxBound _ _ box,passed.2.2⟩,box⟩
    · cases ok
  · cases ok

theorem signedRound (p : Payload) (a : Matrix) (sk : Secrets) (f : Expand) (mu : Digest)
    (d : Wide.Bundle) (v : Seeds) (s : Signature)
    (ok : (Wide.honest a sk f).check ⟨p.idx,lo (asFrame p),mu⟩ d v = some s) :
    (packSig s).length = 3309 ∧ submission (code p.idx) (packSig s) = some (p,s) := by
  obtain ⟨valid,box⟩ := released p a sk f mu d v s ok
  exact ⟨sigSize s valid,(submissionIff _ _ _ _).mpr ⟨rfl,valid,rfl,box⟩⟩

/-- Raw packet operations in the larger game. A signing reply provides
    only the signature bytes, and a submission has no message argument. -/
def attemptBytes (p : Payload) (next : Option (List Byte) → Program b R) : Program b R :=
  .attempt p fun s => next (s.map packSig)

def submitBytes (tag : Byte) (xs : List Byte) : Program b R :=
  match submission tag xs with
  | none => .stop
  | some (p,s) => .submit p s

theorem submitCost (tag : Byte) (xs : List Byte) (r t : Nat) :
    WithinWire r t (submitBytes (b := b) (R := R) tag xs) := by
  unfold submitBytes; split <;> trivial

variable (a : Matrix) (rho : Seed) (pub : Ordinary.Public) (sk : Witness)
variable (f : Source) (past : Issued Payload) (tag : Byte) (xs : List Byte)

def packetWin :=
  ∃ p s, code p.idx = tag ∧ packSig s = xs ∧ wins a rho pub f past p s

theorem packetIff :
    packetWin a rho pub f past tag xs ↔
    ∃ p s, submission tag xs = some (p,s) ∧ wins a rho pub f past p s := by
  constructor
  · rintro ⟨p,s,t,bs,win⟩
    exact ⟨p,s,(submissionIff _ _ _ _).mpr
      ⟨t,⟨win.2.2.1,win.2.2.2.1⟩,bs,win.2.1⟩,win⟩
  · rintro ⟨p,s,hs,win⟩
    obtain ⟨t,_,bs,_⟩ := (submissionIff _ _ _ _).mp hs
    exact ⟨p,s,t,bs,win⟩

theorem packetScore (u : I → R) :
    playBytes (b := b) a rho pub sk f (submitBytes tag xs) past u =
      killed (packetWin a rho pub f past tag xs) (energy (coords b) u) := by
  rw [submitBytes,propext (packetIff a rho pub f past tag xs)]
  cases e : submission tag xs with
  | none => simp [playBytes,killed]
  | some v =>
    cases v with
    | mk p s =>
      have eq : (∃ q t, some (p,s) = some (q,t) ∧ wins a rho pub f past q t) ↔
          wins a rho pub f past p s := by
        constructor
        · rintro ⟨q,t,hs,w⟩; cases hs; exact w
        · intro w; exact ⟨p,s,rfl,w⟩
      rw [eq]
      rfl

#print axioms boxBound
#print axioms released
#print axioms signedRound
#print axioms submitCost
#print axioms packetIff
#print axioms packetScore
end
end LatticePost.Wire
