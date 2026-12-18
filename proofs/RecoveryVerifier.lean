import RecoveryCall
import VerifiedPrefix44
import VerifiedPrefix65

/-! Ordinary verification consumes the entire signature and the exact framed
    bytes. The provider interface is conditional and includes no assertion
    about the internals of a particular OpenSSL build. -/
namespace LatticePost.Reference.CSource.Recovery
open Wire (ProfileId)
open Seeded (Bytes)
set_option maxRecDepth 1024
set_option maxHeartbeats 300000

theorem frame44 (i : ProfileId) (a : Bytes (Codec44.capacity i)) :
    frame .small (Wire.code i) (List.ofFn a) = Sign44.framed i a := by
  have h : (layout .small).label = Codec44.label := by rfl
  rw [frame,h]; rfl

theorem frame65 (p : Wire.Payload) :
    frame .large (Wire.code p.idx) (List.ofFn p.data) = Wire.framed p := by
  have h : (layout .large).label = Wire.label := by rfl
  rw [frame,h]; rfl

theorem candidate44 (i : ProfileId) (xs : Buffer) (sizeSig : xs.length = 2420)
    (a : Bytes (Codec44.capacity i)) :
    (decode .small i xs).1 = some a ↔
      Sign44.Packed.recover (Wire.code i,xs) = some (Sign44.framed i a,xs) := by
  rw [decode44,Sign44.Packed.recoverEq]
  simp only [Recall44.convert,Recall44.decode,sizeSig,Wire.profileCode,
    Option.bind_eq_bind]
  rw [show (guard True : Option Unit) = some () from rfl,Option.bind_some,Option.bind_some]
  cases h : Codec44.recover i (Wire.front 2304 (xs.drop 32)) with
  | none => simp only [Option.bind_none,Option.map_none,reduceCtorEq]
  | some b =>
    constructor
    · intro e; rw [Option.some.inj e]; rfl
    · intro e
      change some (Sign44.framed i b,xs) = some (Sign44.framed i a,xs) at e
      have eq := congrArg Prod.fst (Option.some.inj e)
      have body := (List.cons.inj (List.append_cancel_left eq)).2
      have bytes := congrArg (Wire.front (Codec44.capacity i)) body
      rw [Wire.wholePrefix,Wire.wholePrefix] at bytes
      rw [bytes]

/-- Mode 65 parses the full packet in the ordinary judge. The C decoder
    itself reads only the response. Keep this parsing premise explicit. -/
theorem candidate65 (p : Wire.Payload) (xs : Buffer) (s : ClassicalGame.Signature)
    (parsed : Wire.parseSig xs = some s) :
    (decode .large p.idx xs).1 = some p.data ↔
      Reference.Mode65.recover (Wire.code p.idx) xs = some (p,s) := by
  have field : s.2.1 = Wire.unpackZ (Wire.front 3200 (xs.drop 48)) := by
    obtain ⟨ok,rfl⟩ := (Wire.parseSigIff _ _).mp parsed
    exact (congrArg (fun v : ClassicalGame.Signature => v.2.1) (Wire.sigRound s ok)).symm
  rw [Reference.Mode65.recoverEq]
  simp only [Wire.submission,Wire.profileCode,parsed,Option.bind_eq_bind]
  rw [Option.bind_some,Option.bind_some]
  rw [field,← decode65]
  cases h : (decode .large p.idx xs).1 with
  | none => simp only [Option.bind_none,Option.map_none,reduceCtorEq]
  | some a =>
    change some a = some p.data ↔ some ((⟨p.idx,a⟩ : Wire.Payload),s) = some (p,s)
    cases p
    simp

/-- A provider specification for one public key and a chosen prefix.
    Both directions require agreement on acceptance. Setup can fail independently. -/
def agrees44 (e : Provider) (a : Sign44.Matrix) (pk : Buffer) (src : Wire.Source) (n : Nat) :=
  ∀ xs input, e.verify .small pk xs input = 1 ↔ Sign44.strictOrdinary a pk src n (input,xs)

def agrees65 (e : Provider) (a : PointMass.Matrix) (pk : Buffer) (src : Wire.Source) (n : Nat) :=
  ∀ xs input, e.verify .large pk xs input = 1 ↔
    Reference.Mode65.strictOrdinary a pk (Key.Import65.topBytes pk) src n input xs

theorem authenticated44 (e : Provider) (a : Sign44.Matrix) (pk xs : Buffer)
    (src : Wire.Source) (n : Nat) (agree : agrees44 e a pk src n)
    (sizeSig : xs.length = 2420) (i : ProfileId) (msg : Bytes (Codec44.capacity i)) :
    accepted .small i e pk xs msg ↔
      ready e ∧ Recall44.convert (Wire.code i,xs) = some (Sign44.framed i msg,xs) ∧
      Sign44.strictOrdinary a pk src n (Sign44.framed i msg,xs) := by
  unfold accepted
  rw [frame44,agree,candidate44 i xs sizeSig,Sign44.Packed.recoverEq,and_left_comm]

theorem authenticated65 (e : Provider) (a : PointMass.Matrix) (pk xs : Buffer)
    (src : Wire.Source) (n : Nat) (agree : agrees65 e a pk src n) (p : Wire.Payload) :
    accepted .large p.idx e pk xs p.data ↔ ready e ∧
      (∃ s, Wire.submission (Wire.code p.idx) xs = some (p,s)) ∧
      Reference.Mode65.strictOrdinary a pk (Key.Import65.topBytes pk) src n (Wire.framed p) xs := by
  unfold accepted
  rw [frame65,agree]
  constructor
  · rintro ⟨dec,setup,ok⟩
    obtain ⟨s,_,parsed,_⟩ := id ok
    refine ⟨setup,⟨s,?_⟩,ok⟩
    rw [← Reference.Mode65.recoverEq]
    exact (candidate65 p xs s parsed).mp dec
  · rintro ⟨setup,⟨s,hit⟩,ok⟩
    have h := (Wire.submissionIff _ _ _ _).mp hit
    have parsed := (Wire.parseSigIff _ _).mpr ⟨h.2.1,h.2.2.1⟩
    rw [← Reference.Mode65.recoverEq] at hit
    exact ⟨(candidate65 p xs s parsed).mpr hit,setup,ok⟩

#print axioms frame44
#print axioms frame65
#print axioms candidate44
#print axioms candidate65
#print axioms authenticated44
#print axioms authenticated65
end LatticePost.Reference.CSource.Recovery
