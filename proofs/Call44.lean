import PackedLoops
import BallArray
import SignerCount

/-! Join both fixed array scans, packing, and arbitrary sequential
    budgets to the mode 44 byte judge. -/
namespace LatticePost.Sign44.Checked
open Seeded (Bytes)
open Wire (Source)
open Stream (Byte)
open Reference
noncomputable section

def offsets (i : Profile) (x : RandomMask) : Option (Mask (source i)) :=
  (ScanArray.sample 1024 45 (source i) (List.ofFn x)).map fun words j =>
    ⟨(words[j.val]?.getD 0) % source i,Nat.mod_lt _ (positive i)⟩

theorem offsetsEq (i : Profile) (x : RandomMask) :
    offsets i x = Machine.offsets i x := by
  rw [offsets,ScanArray.sampleEq (positive i)]
  rfl

def trial (a : Matrix) (sk : Secrets) (src : Source) (pk : List Byte)
    (i : Profile) (msg : Bytes (Codec44.capacity i)) (words : RandomMask) : Result :=
  (offsets i words).bind fun x =>
    let lo := Packed.maskBase i msg
    let y := maskAt lo x
    let v := Packed.oracle src (digestBytes src pk (framed i msg),
      encode (flatten (Machine.matrixProduct a y)))
    (BallArray.sample 39 217 (src (false,List.ofFn v))).map fun c =>
      Machine.finish a sk (relation a sk) (width i) lo y v c

theorem trialEq (a : Matrix) (sk : Secrets) (src : Source) (pk : List Byte)
    (i : Profile) (msg : Bytes (Codec44.capacity i)) (words : RandomMask) :
    trial a sk src pk i msg words = Packed.trial a sk src pk i msg words := by
  simp only [trial,offsetsEq,BallArray.mode44,Packed.trial,Machine.challenge,Machine.sampleBallEq]

variable (a : Matrix) (sk : Secrets) (rho : Rho) (src : Source) (f : Expand)
  (i : Profile) (msg : Bytes (Codec44.capacity i))

def draw (x : RandomMask) : Signer.Event Signature :=
  trial a sk src (pkBytes rho (compress (relation a sk))) i msg x

def correct (s : Signature) :=
  (Packed.serialize s).length = 2420 ∧
  Packed.recover (Wire.code i,Packed.serialize s) =
    some (framed i msg,Packed.serialize s) ∧
  ordinary a (pkBytes rho (compress (relation a sk))) src f (framed i msg,Packed.serialize s)

theorem honest (agrees : ∀ v c, ball src v = some c → f v = c)
    (x : RandomMask) (s : Signature) (ok : draw a sk rho src i msg x = some (some s)) :
    correct a sk rho src f i msg s := by
  rw [draw,trialEq] at ok
  exact Packed.honest a sk rho src f agrees i msg x s ok

theorem call (agrees : ∀ v c, ball src v = some c → f v = c)
    (tape : Nat → RandomMask) (j left cap : Nat) (valid ready : Bool) (s : Signature)
    (ok : (Signer.call valid ready (draw a sk rho src i msg ∘ tape) j left cap).status =
      .sent s) :
    correct a sk rho src f i msg s := by
  obtain ⟨k,_,_,_,hit⟩ := Signer.release _ ok
  simp only [Function.comp_apply] at hit
  exact honest a sk rho src f i msg agrees (tape (j+k)) s hit

#print axioms trialEq
#print axioms honest
#print axioms call
end
end LatticePost.Sign44.Checked
