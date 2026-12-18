import PolyFinish
import WriterReadback

/-! The commitment fields start at byte 64, after the digest. The source
    is any common successful XOF, abstracted as a function on bytes. -/
namespace LatticePost.Reference.CSource.Polynomial



theorem flatRows {n : Nat} (x : Fin n → Words) (p : Fin n → Transform.Poly)
    (h : ∀ r, x r = words (p r)) (i : Fin (n*256)) :
    flat x i < 8380417 ∧ ((flat x i : Nat) : Int) = flat (fun r j => ((p r j).val : Int)) i := by
  rw [funext h]
  exact ⟨Fin.isLt _,rfl⟩

def hash44 (src : Wire.Source) (mu : Sign44.Digest) (w : Fin Writer.M44.W → Nat) :=
  let out := Writer.execute 64 Writer.M44.HIGH_BITS (fun j => Mode44.high (w j)) 0 (fun _ => 0)
  Stream.first Writer.M44.SEED (src (false,List.ofFn mu ++ List.ofFn (Writer.slice 64 Writer.M44.HIGH_BYTES out.1)))

theorem hash44Eq (src : Wire.Source) (mu : Sign44.Digest) (w : Fin Writer.M44.W → Nat)
    (h : ∀ j, w j < 8380417) :
    hash44 src mu w = Sign44.challengeHash src (mu,Sign44.encode (fun j => w j)) :=
  Writer.highFromWords44 src mu w h (fun _ => 0) (fun _ => rfl)

def seed44 (src : Wire.Source) (mu : Sign44.Digest) (a : Sign44.Matrix) (y : Sign44.Vector) :=
  hash44 src mu (flat (row44 a y))

theorem range44 (a : Sign44.Matrix) (y : Sign44.Vector) (h : bounded y)
    (j : Fin Writer.M44.W) : flat (row44 a y) j < 8380417 := by
  exact (flatRows (row44 a y) (Sign44.Machine.rowProduct a y)
    (fun r => row44Eq a y r h) j).1

theorem image44 (a : Sign44.Matrix) (y : Sign44.Vector) (h : bounded y) :
    (fun j : Fin 1024 => ((flat (row44 a y) j : Nat) : Int)) =
      Sign44.flatten (Sign44.Machine.matrixProduct a y) := by
  exact funext fun j => (flatRows (row44 a y) (Sign44.Machine.rowProduct a y)
    (fun r => row44Eq a y r h) j).2

theorem seed44Eq (src : Wire.Source) (mu : Sign44.Digest) (a : Sign44.Matrix) (y : Sign44.Vector)
    (h : bounded y) :
    seed44 src mu a y =
    Sign44.challengeHash src (mu,Sign44.encode (Sign44.flatten (Sign44.Machine.matrixProduct a y))) := by
  rw [seed44,hash44Eq _ _ _ (range44 a y h),image44 a y h]

def hash65 (src : Wire.Source) (mu : ClassicalGame.Digest) (w : Fin Writer.M65.W → Nat) :=
  let out := Writer.execute 64 Writer.M65.HIGH_BITS (fun j => Mode65.high (w j)) 0 (fun _ => 0)
  Stream.first Writer.M65.SEED (src (false,List.ofFn mu ++ List.ofFn (Writer.slice 64 Writer.M65.HIGH_BYTES out.1)))

theorem hash65Eq (src : Wire.Source) (mu : ClassicalGame.Digest) (w : Fin Writer.M65.W → Nat)
    (h : ∀ j, w j < 8380417) :
    hash65 src mu w = Wire.rawH src (mu,ClassicalGame.encode (fun j => w j)) :=
  Writer.highFromWords65 src mu w h (fun _ => 0) (fun _ => rfl)

def seed65 (src : Wire.Source) (mu : ClassicalGame.Digest) (a : PointMass.Matrix) (y : ClassicalGame.Vector) :=
  hash65 src mu (flat (row65 a y))

theorem range65 (a : PointMass.Matrix) (y : ClassicalGame.Vector) (h : bounded y)
    (j : Fin Writer.M65.W) : flat (row65 a y) j < 8380417 := by
  exact (flatRows (row65 a y) (Reference.Mode65.rowProduct a y)
    (fun r => row65Eq a y r h) j).1

theorem image65 (a : PointMass.Matrix) (y : ClassicalGame.Vector) (h : bounded y) :
    (fun j : Fin 1536 => ((flat (row65 a y) j : Nat) : Int)) =
      ClassicalGame.flatten (Reference.Mode65.product a y) := by
  exact funext fun j => (flatRows (row65 a y) (Reference.Mode65.rowProduct a y)
    (fun r => row65Eq a y r h) j).2

theorem seed65Eq (src : Wire.Source) (mu : ClassicalGame.Digest) (a : PointMass.Matrix) (y : ClassicalGame.Vector)
    (h : bounded y) :
    seed65 src mu a y =
    Wire.rawH src (mu,ClassicalGame.encode (ClassicalGame.flatten (Reference.Mode65.product a y))) := by
  rw [seed65,hash65Eq _ _ _ (range65 a y h),image65 a y h]

#print axioms seed44Eq
#print axioms seed65Eq
end LatticePost.Reference.CSource.Polynomial
