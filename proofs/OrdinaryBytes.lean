import RoundedSeed
import WirePacket

/-! Pass a separate message and signature to ordinary verification.
    All output conversion is local. The verifier never tries to decode a
    message from a signature and never inspects a response interval. -/
namespace LatticePost.RoundedBridge
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open FullColumn

abbrev Packet := Option (List Byte × List Byte)

def encode : Submission → Packet
  | none => none
  | some (m,s) => if Wire.allowed s then
      (Wire.recover m).map (fun p => (Wire.framed p,Wire.packSig s)) else none

theorem encoding (p : Wire.Payload) (s : Signature) (ok : Wire.allowed s) :
    encode (some (Wire.asFrame p,s)) = some (Wire.framed p,Wire.packSig s) ∧
    (Wire.packSig s).length = 3309 ∧ Wire.parseSig (Wire.packSig s) = some s :=
  ⟨by simp [encode,ok,Wire.payloadRound],Wire.sigSize s ok,(Wire.parseSigIff _ _).mpr ⟨ok,rfl⟩⟩

def messageDigest (src : Wire.Source) (pk msg : List Byte) : Digest :=
  let tr := Stream.first 64 (src (false,pk))
  Stream.first 64 (src (false,List.ofFn tr ++ [0,0] ++ msg))

def byteJudge (src : Wire.Source) (rho : Seed) (a : Matrix) (pub : Ordinary.Public) :
    Packet → Option Check
  | none => none
  | some (msg,bytes) =>
    (Wire.parseSig bytes).map fun s =>
      let mu := messageDigest src (Wire.publicBytes rho pub) msg
      ⟨Ordinary.checkPoint a pub (Wire.rawExpand src) mu s,fun v => decide (s.1 = v)⟩

variable (e : Aux) (roots' : Roots) (pad : Pads) (h : Oracle) (rho : Seed)
variable (a : Matrix) (pub : Ordinary.Public)

theorem byteMessage (p : Wire.Payload) :
    messageDigest (Wire.external e roots' pad h) (Wire.publicBytes rho pub) (Wire.framed p) =
      digest e rho pub (Wire.asFrame p) := Wire.digestAgrees _ _ _ _ _ _ _

omit [LinearOrder R] [OrderedRing R] in
theorem byteValue (p : Wire.Payload) (s : Signature) (weight : R) :
    value h weight (byteJudge (Wire.external e roots' pad h) rho a pub
      (encode (some (Wire.asFrame p,s)))) =
    value h weight (ordinary a pub (expansion e) (digest e rho pub) (some (Wire.asFrame p,s))) := by
  by_cases ok : Wire.allowed s
  · obtain ⟨out,_,parse⟩ := encoding p s ok
    rw [out,byteJudge,parse]
    simp only [ordinary,Option.map_some,byteMessage,Wire.expansionAgrees,ok.1,ok.2,true_and]
  · rw [encode,if_neg ok,byteJudge,value,ordinary,value,winValue]
    split
    · rename_i yes
      have test := _root_.of_decide_eq_true yes
      exact False.elim (ok ⟨test.1,test.2.1⟩)
    · rfl

omit [LinearOrder R] [OrderedRing R] in
theorem byteForward (past : Issued Frame) (w : View) (p : Wire.Payload) (s : Signature)
    (weight : R) :
    let d := digest e rho pub
    let out := QuantumForgery.forward a pub (expansion e) d past w (Wire.asFrame p) s
    value h weight (byteJudge (Wire.external e roots' pad h) rho a pub (encode out)) =
      value h weight (ordinary a pub (expansion e) d out) := by
  dsimp only [QuantumForgery.forward]
  split
  · rfl
  · split
    · exact byteValue _ _ _ _ _ _ _ _ _ _
    · rfl

#print axioms encoding
#print axioms byteMessage
#print axioms byteValue
#print axioms byteForward
end
end LatticePost.RoundedBridge
