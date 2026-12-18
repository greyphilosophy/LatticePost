import WriterModes
import SourceField
import ScalarField

/-! Close the loop between the two extracted operations. Every field is
    recoverable after all subsequent writes, including the last shared byte. -/
namespace LatticePost.Reference.CSource.Writer

theorem readback {bits n b : Nat} (ok : Bits.supported bits) (fit : n*bits ≤ 8*b)
    (size : n*bits < 2^32) (base : Nat) (xs : Fin n → Nat) (a : Memory)
    (zero : cleared base b a) (j : Fin n) :
    let result := slice base b (execute base bits xs 0 a).1
    fieldRead (Bits.read result) j.val bits = xs j % 2^bits := by
  have room : (2^bits)^n ≤ 256^b := by
    rw [show (256 : Nat) = 2^8 by decide,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm bits]
    exact Nat.pow_le_pow_right (by decide) fit
  dsimp only
  rw [(readFieldEq ok fit size _ j).2,encode ok size _ _ _ _ zero,Bits.packEq ok,
    Wire.packRound _ _ room]
  rfl

theorem highFromWords44 (src : Wire.Source) (mu : Sign44.Digest)
    (w : Fin M44.W → Nat) (range : ∀ j, w j < 8380417) (a : Memory)
    (zero : cleared 64 M44.HIGH_BYTES a) :
    let out := execute 64 M44.HIGH_BITS (fun j => Mode44.high (w j)) 0 a
    Stream.first M44.SEED (src (false,List.ofFn mu ++ List.ofFn (slice 64 M44.HIGH_BYTES out.1)))
      = Sign44.challengeHash src (mu, Sign44.encode (fun j => w j)) := by
  have eq : (fun j => Mode44.high (w j)) =
      (fun j => (Sign44.encode (fun k => w k) j).val) := by
    funext j
    exact (Int.toNat_natCast _).symm.trans (congrArg Int.toNat (high44 _ (range j)))
  rw [eq]
  exact commitment44 src (mu,Sign44.encode (fun j => w j)) a zero

theorem highFromWords65 (src : Wire.Source) (mu : ClassicalGame.Digest)
    (w : Fin M65.W → Nat) (range : ∀ j, w j < 8380417) (a : Memory)
    (zero : cleared 64 M65.HIGH_BYTES a) :
    let out := execute 64 M65.HIGH_BITS (fun j => Mode65.high (w j)) 0 a
    Stream.first M65.SEED (src (false,List.ofFn mu ++ List.ofFn (slice 64 M65.HIGH_BYTES out.1)))
      = Wire.rawH src (mu, ClassicalGame.encode (fun j => w j)) := by
  have eq : (fun j => Mode65.high (w j)) =
      (fun j => (ClassicalGame.encode (fun k => w k) j).val) := by
    funext j
    exact (Int.toNat_natCast _).symm.trans (congrArg Int.toNat (high65 _ (range j)))
  rw [eq]
  exact commitment65 src (mu,ClassicalGame.encode (fun j => w j)) a zero

#print axioms readback
#print axioms highFromWords44
#print axioms highFromWords65
end LatticePost.Reference.CSource.Writer
