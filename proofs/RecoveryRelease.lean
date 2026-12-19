import RecoveryVerifier

/-! Apply the existing finite signing report theorems to the concrete
    decoder and publication policy. Decode before trusting the provider.
    A provider error cannot change the decoder observations. -/
namespace LatticePost.Reference.CSource.Recovery
open Wire (ProfileId)
open Seeded (Bytes)
open Stream (Byte)
set_option maxRecDepth 1024
set_option maxHeartbeats 600000

def request (m : Mode) (e : Provider) (i : ProfileId) (pk xs : Buffer) :=
  recover m e (Wire.code i) (some pk) (some xs) true (capacity m i)

theorem beforeReply (m : Mode) (e : Provider) (i : ProfileId) (pk xs : Buffer)
    (key : pk.length = (layout m).publicBytes)
    (sig : xs.length = (layout m).signatureBytes)
    (msg : Bytes (capacity m i)) (dec : (decode m i xs).1 = some msg) :
    (request m e i pk xs).decisions = publicTrace i (layout m).count msg := by
  rw [request,validCall _ _ _ _ _ key sig]
  simp only [candidate,dec,decisionsOfSuccess m i xs msg dec,verify]
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

/-- The caller's equality check is separate from the verifier reply.
    Copy exactly the candidate only when the original message matches. -/
def gate (m : Mode) (msg xs : Buffer) (r : Report) : Int × Buffer :=
  if r.status = 1 ∧ r.output = some msg then (1,xs)
  else (-2,zeros (layout m).signatureBytes)

theorem gateOK (m : Mode) (i : ProfileId) (pk xs : Buffer) (msg : Bytes (capacity m i)) :
    gate m (List.ofFn msg) xs (published m i pk xs msg) = (1,xs) := by
  simp [gate,published]

theorem gateFailure (m : Mode) (msg xs : Buffer) (r : Report)
    (bad : r.status ≠ 1 ∨ r.output ≠ some msg) :
    gate m msg xs r = (-2,zeros (layout m).signatureBytes) := by
  unfold gate
  apply if_neg
  intro h
  exact bad.elim (fun f => f h.1) (fun f => f h.2)

structure Guarantee (m : Mode) (i : ProfileId) (pk xs : Buffer) (msg : Bytes (capacity m i)) : Prop where
  signatureSize : xs.length = (layout m).signatureBytes
  report : ∀ e, request m e i pk xs = verify m e pk xs
    (frame m (Wire.code i) (List.ofFn msg)) (List.ofFn msg) (publicTrace i (layout m).count msg)
  decisions : ∀ e, (request m e i pk xs).decisions = publicTrace i (layout m).count msg
  issue : ∀ e, ready e → e.verify m pk xs (frame m (Wire.code i) (List.ofFn msg)) = 1 →
    request m e i pk xs = published m i pk xs msg ∧
    gate m (List.ofFn msg) xs (request m e i pk xs) = (1,xs)

theorem guarantee (m : Mode) (i : ProfileId) (pk xs : Buffer)
    (key : pk.length = (layout m).publicBytes) (sig : xs.length = (layout m).signatureBytes)
    (msg : Bytes (capacity m i)) (dec : (decode m i xs).1 = some msg) :
    Guarantee m i pk xs msg := by
  refine ⟨sig,?_,fun e => beforeReply m e i pk xs key sig msg dec,?_⟩
  · intro e
    rw [request,validCall _ _ _ _ _ key sig]
    simp only [candidate,dec,decisionsOfSuccess m i xs msg dec]
  intro e setup reply
  have eq : request m e i pk xs = published m i pk xs msg :=
    (validCall m e i pk xs key sig).trans (publish m i e pk xs msg ⟨dec,setup,reply⟩)
  exact ⟨eq,by rw [eq]; exact gateOK _ _ _ _ _⟩

#print axioms beforeReply
#print axioms gateOK
#print axioms gateFailure
#print axioms guarantee
end LatticePost.Reference.CSource.Recovery

namespace LatticePost.Reference.Key.Import44
open Sign44 Signer
open Stream (Byte)
open Seeded (Bytes)

theorem recoverReport (a : Matrix) (src : Wire.Source) (sk pub : List Byte)
    (ok : initializeKey (p := 16) 4 rel src sk pub = some a) (i : Wire.ProfileId)
    (msg : Bytes (Codec44.capacity i)) (random : Nat → Bytes 4276)
    (valid ready : Bool) (cap : Nat) (st : State) (qs : List (Job (List Byte)))
    (r : Signer.Result (List Byte)) (xs : List Byte)
    (mem : (byteJob (Checked.draw a (secret sk pub) (Wire.front 32 pub) src i msg)
      Packed.serialize random valid ready cap,r) ∈ reports st qs)
    (sent : r.status = .sent xs) :
    CSource.Recovery.Guarantee .small i pub xs msg ∧
    ∀ n, 248 ≤ n → strictOrdinary a pub src n (framed i msg,xs) := by
  obtain ⟨len,packet,judge⟩ := verifiedPrefix a src sk pub ok i msg random valid ready cap
    st qs r xs mem sent
  have key := (judge 248 (Nat.le_refl _)).1
  have decoded := (CSource.Recovery.candidate44 i xs len msg).mpr packet
  exact ⟨CSource.Recovery.guarantee .small i pub xs key len msg decoded,judge⟩

#print axioms recoverReport
end LatticePost.Reference.Key.Import44

namespace LatticePost.Reference.Key.Import65
open Signer QuantumForgery Wide.ForgeryGame
open Stream (Byte)
open Seeded (Bytes)
open PointMass (Matrix)

theorem recoverReport (a : Matrix) (src : Wire.Source) (sk pub : List Byte)
    (ok : initializeKey (p := 30) 5 rel src sk pub = some a) (p : Wire.Payload)
    (random : Nat → Bytes 5300) (valid ready : Bool) (cap : Nat)
    (st : State) (qs : List (Job (List Byte))) (r : Result (List Byte)) (xs : List Byte)
    (mem : (byteJob (Mode65.draw a (witness mode65 sk pub) (Wire.front 32 pub) src p)
      Mode65.serialize random valid ready cap,r) ∈ reports st qs)
    (sent : r.status = .sent xs) :
    CSource.Recovery.Guarantee .large p.idx pub xs p.data ∧
    ∀ n, 248 ≤ n → Mode65.strictOrdinary a pub (topBytes pub) src n (Wire.framed p) xs := by
  obtain ⟨len,⟨s,packet⟩,judge⟩ := verifiedPrefix a src sk pub ok p random valid ready cap
    st qs r xs mem sent
  have key := (installedPK a src sk pub ((initializeKeyIff _ _ _ _ _).mp ok).2).1
  have size : pub.length = 1952 := (congrArg List.length key).trans (Wire.publicSize _ _)
  have submitted := packet
  rw [Mode65.recoverEq] at submitted
  have parts := (Wire.submissionIff _ _ _ _).mp submitted
  have parsed := (Wire.parseSigIff _ _).mpr ⟨parts.2.1,parts.2.2.1⟩
  have decoded := (CSource.Recovery.candidate65 p xs s parsed).mpr packet
  exact ⟨CSource.Recovery.guarantee .large p.idx pub xs size len p.data decoded,judge⟩

#print axioms recoverReport
end LatticePost.Reference.Key.Import65
