import VerifierPrefix

/-! Mode 65 verifies on the same finite challenge or any longer
    prefix. The public-key check uses the supplied bytes. -/
namespace LatticePost.Reference.Mode65
open ClassicalGame PointMass Transform Bounds QuantumForgery Wide.ForgeryGame
open Stream (Byte RandomMask)

def prefixBall (src : Wire.Source) (n : Nat) (v : Seeds) : Option Challenge :=
  let ts := Stream.sample (Wire.rawBall src v) n
  if ok : ts.length = 49 then some ⟨ts,ok⟩ else none

theorem continued (src : Wire.Source) (v : Seeds) {n : Nat} (le : 248 ≤ n)
    (filled : Wire.rawBad src v = false) :
    prefixBall src n v = some (Wire.rawExpand src v) := by
  have len : (Stream.sample (Wire.rawBall src v) 248).length = 49 := by
    simpa [Wire.rawBad] using filled
  simp only [prefixBall,Stream.longer65 _ le len,Wire.rawExpand,Stream.expandTape,dif_pos len]

theorem parsedSeed (a : Matrix) (x : Witness) (rho : Seeded.Seed) (src : Wire.Source)
    (p : Wire.Payload) (words : RandomMask) (s : Signature)
    (hit : draw a x rho src p words = some (some s)) :
    Wire.parseSig (serialize s) = some s ∧ Wire.rawBad src s.1 = false := by
  rw [draw,trialEq] at hit
  split at hit
  · simp only [model] at hit
    split at hit
    · cases hit
    · rename_i filled
      have accepted := Option.some.inj hit
      let d := bundle p.idx words
      have win := (Audit.honestPacket a x rho src p d s accepted).2.2
      have ok : Wire.allowed s := ⟨win.2.2.1,win.2.2.2.1⟩
      have seed := (Audit.acceptedPoint a x (Wire.rawExpand src)
        (Wire.attemptInput src (Wire.publicBytes rho (publicKey x a)) p)
        d _ s accepted).1
      refine ⟨(Wire.parseSigIff _ _).mpr ⟨ok,(serializeEq s).symm⟩,?_⟩
      rw [seed]
      exact Bool.eq_false_iff.mpr filled
  · cases hit

def strictOrdinary (a : Matrix) (pk : List Byte) (pub : Ordinary.Public)
    (src : Wire.Source) (n : Nat) (msg xs : List Byte) : Prop :=
  ∃ s c, Wire.parseSig xs = some s ∧ prefixBall src n s.1 = some c ∧
    s.1 = Wire.rawH src (Ordinary.checkPoint a pub (fun _ => c)
      (RoundedBridge.messageDigest src pk msg) s)

open Classical in
private theorem accepted (h : Oracle) (v : Seeds) (input : Input) (test : Check)
    (eq : some (⟨input,fun w => decide (v = w)⟩ : Check) = some test)
    (ok : test.accept (h test.input) = true) : v = h input := by
  cases eq
  exact of_decide_eq_true ok

private theorem atSeed (a : Matrix) (pub : Ordinary.Public) (f : Expand)
    (mu : Digest) (s : Signature) :
    Ordinary.checkPoint a pub f mu s = Ordinary.checkPoint a pub (fun _ => f s.1) mu s := rfl

theorem strictOfFilled (a : Matrix) (src : Wire.Source) (rho : Seeded.Seed)
    (pub : Ordinary.Public) (msg xs : List Byte) (s : Signature)
    (parsed : Wire.parseSig xs = some s) (filled : Wire.rawBad src s.1 = false)
    (test : Check) (res : RoundedBridge.byteJudge src rho a pub (some (msg,xs)) = some test)
    (ok : test.accept (Wire.rawH src test.input) = true) (n : Nat) (le : 248 ≤ n) :
    strictOrdinary a (Wire.publicBytes rho pub) pub src n msg xs := by
  refine ⟨s,Wire.rawExpand src s.1,parsed,continued src s.1 le filled,?_⟩
  rw [RoundedBridge.byteJudge,parsed,Option.map_some] at res
  have h := accepted (Wire.rawH src) s.1
    (Ordinary.checkPoint a pub (Wire.rawExpand src)
      (RoundedBridge.messageDigest src (Wire.publicBytes rho pub) msg) s) test res ok
  rw [atSeed] at h
  exact h

#print axioms continued
#print axioms parsedSeed
#print axioms strictOfFilled
end LatticePost.Reference.Mode65

namespace LatticePost.Reference.Key.Import65
open Signer QuantumForgery Wide.ForgeryGame
open Stream (Byte)
open Seeded (Bytes)
open PointMass (Matrix)

theorem verifiedPrefix (a : Matrix) (src : Wire.Source) (sk pub : List Byte)
    (ok : initializeKey (p := 30) 5 rel src sk pub = some a) (p : Wire.Payload)
    (random : Nat → Bytes 5300) (valid ready : Bool) (cap : Nat)
    (st : State) (qs : List (Job (List Byte))) (r : Result (List Byte)) (xs : List Byte)
    (mem : (byteJob (Mode65.draw a (witness mode65 sk pub) (Wire.front 32 pub) src p)
      Mode65.serialize random valid ready cap,r) ∈ reports st qs)
    (sent : r.status = .sent xs) :
    xs.length = 3309 ∧
    (∃ s, Mode65.recover (Wire.code p.idx) xs = some (p,s)) ∧
    ∀ n, 248 ≤ n → Mode65.strictOrdinary a pub (topBytes pub) src n (Wire.framed p) xs := by
  have key := ((initializeKeyIff _ _ _ _ _).mp ok).2
  have pk : pub = Wire.publicBytes (Wire.front 32 pub) (topBytes pub) := by
    obtain ⟨eq,top⟩ := installedPK _ _ _ _ key
    rw [top]
    exact eq
  obtain ⟨len,recov,test,res,good⟩ := verified a src sk pub ok p random valid ready cap st qs r xs mem sent
  refine ⟨len,recov,?_⟩
  intro n le
  obtain ⟨j,_,s,pack,hit⟩ := provenance _ _ _ _ _ _ _ _ _ _ mem sent
  obtain ⟨parsed,filled⟩ := Mode65.parsedSeed _ _ _ _ _ _ _ hit
  rw [pack] at parsed
  have validSig := Mode65.strictOfFilled _ _ _ _ _ _ _ parsed filled test res good n le
  rw [← pk] at validSig
  exact validSig

#print axioms verifiedPrefix
end LatticePost.Reference.Key.Import65
