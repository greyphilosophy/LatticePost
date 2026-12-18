import KeySource
import SourceField
import KeyValidation
import PolyWords

/-! Exact field loads from the three packed blocks. The first byte of the next
    block is never borrowed by a load at the preceding boundary. -/
namespace LatticePost.Reference.CSource.Expansion
open Seeded (Bytes)
open Stream (Byte)
open PointMass (Tuple)
open Wire (front)
open CValue

def fields {b : Nat} (w n : Nat) (xs : Bytes b) : Tuple n (2^w) :=
  fun i => Fin.ofNat _ (fieldRead (Bits.read xs) i.val w)

theorem loads {w n b : Nat} (ok : Bits.supported w) (size : n*w = 8*b)
    (room : n*w < 2^32) (xs : Bytes b) (i : Fin n) :
    (∀ j, Bits.touches (i.val*w) w j → j < b) ∧
    fieldRead (Bits.read xs) i.val w = (Key.fields w n xs i).val := by
  rw [Key.blockEq ok size]
  exact readFieldEq ok (Nat.le_of_eq size) room xs i

theorem fieldsEq {w n b : Nat} (ok : Bits.supported w) (size : n*w = 8*b)
    (room : n*w < 2^32) (xs : Bytes b) : fields w n xs = Key.fields w n xs := by
  funext i
  rw [fields,(loads ok size room xs i).2]
  exact Fin.ext (Nat.mod_eq_of_lt (Key.fields w n xs i).isLt)

def decode (d : Key.Layout) (raw pk : List Byte) : Key.Blocks d :=
  ⟨front 32 raw,front 32 (raw.drop 32),front 64 (raw.drop 64),
   fields d.w d.n (front d.shorts (raw.drop 128)),
   fields 13 d.m (front d.lows (raw.drop (128+d.shorts))),
   front 32 pk,fields 10 d.m (front d.tops (pk.drop 32))⟩

structure Fits (d : Key.Layout) : Prop where
  small : d.n*d.w < 2^32
  low : d.m*13 < 2^32
  high : d.m*10 < 2^32

theorem fits44 : Fits Key.mode44 := by constructor <;> decide
theorem fits65 : Fits Key.mode65 := by constructor <;> decide

theorem decodeEq {d : Key.Layout} (fit : Fits d) (raw pk : List Byte) :
    decode d raw pk = Key.read d raw pk := by
  simp only [decode,Key.read,List.drop_drop,fieldsEq d.width d.shortSize fit.small,
    fieldsEq (by unfold Bits.supported; decide) d.lowSize fit.low,
    fieldsEq (by unfold Bits.supported; decide) d.topSize fit.high]

theorem indexEq (i j : Nat) (hi : i < 11) (hj : j < 256) :
    index i j = 256*i+j ∧ index i j < 2816 := by
  unfold index add32 mul32
  rw [Nat.mul_comm i]
  omega

theorem rowOrder (n : Nat) (hn : n ≤ 11) :
    (List.range n).flatMap (fun i => (List.range 256).map (index i)) = List.range (256*n) := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [@List.range_succ i,List.flatMap_append,List.flatMap_singleton,ih (by omega),
      Nat.mul_succ,List.range_add]
    congr 1
    exact List.map_congr_left fun j hj => (indexEq i j hn (List.mem_range.mp hj)).1

#print axioms decodeEq
#print axioms rowOrder
end LatticePost.Reference.CSource.Expansion
