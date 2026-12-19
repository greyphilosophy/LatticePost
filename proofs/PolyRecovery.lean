import PolyBytes

/-! Transfer pre-verification recovery directly to a successful byte-tape
    trial. Here t is arbitrary, and the public key need only have the
    right length. Nothing in this theorem forces provider acceptance. -/
namespace LatticePost.Reference.CSource.Polynomial
open Recovery (Buffer layout Guarantee)
open Seeded (Bytes)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem success {out : Bool × Buffer} {seed sig : Buffer}
    (h : output seed out = (true,sig)) : out.1 = true ∧ seed ++ out.2 = sig := by
  have parts := Prod.mk.inj h
  rw [if_pos parts.1] at parts
  exact parts

theorem candidate44 (a : Sign44.Matrix) (sk : Sign44.Secrets) (src : Wire.Source)
    (pk : Buffer) (len : pk.length = (layout .small).publicBytes)
    (i : Wire.ProfileId) (msg : Bytes (Codec44.capacity i)) (t : Sign44.Full) (b : Bytes 4276)
    (sig : Buffer) (ok : fromBytes44 a sk src pk i msg t b = some (true,sig)) :
    Guarantee .small i pk sig msg := by
  rw [join44,attempt44] at ok
  obtain ⟨x,_,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c,_,done⟩ := Option.map_eq_some_iff.mp next
  obtain ⟨valid,rfl⟩ := success done
  exact recovery44 a sk t i msg x c pk len _ valid

theorem candidate65 (a : PointMass.Matrix) (sk : ClassicalGame.Secrets) (src : Wire.Source)
    (pk : Buffer) (len : pk.length = (layout .large).publicBytes)
    (p : Wire.Payload) (t : ClassicalGame.Full) (b : Bytes 5300)
    (sig : Buffer) (ok : fromBytes65 a sk src pk p t b = some (true,sig)) :
    Guarantee .large p.idx pk sig p.data := by
  rw [join65,attempt65] at ok
  obtain ⟨x,_,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c,_,done⟩ := Option.map_eq_some_iff.mp next
  obtain ⟨valid,rfl⟩ := success done
  exact recovery65 a sk t p x c pk len _ valid

#print axioms candidate44
#print axioms candidate65
end LatticePost.Reference.CSource.Polynomial
