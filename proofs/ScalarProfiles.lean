import ScalarSource
import Codec44

/-! Exhaustive table agreement, including the sentinel value on invalid tags.
    The divider in width is used only after profile recognition. -/
namespace LatticePost.Reference.CSource
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem tagTable : ∀ t : Fin 256,
    radix t.val = ((Wire.profile t).map Wire.radix).getD 0 ∧
    (if radix t.val = 512 then 33 else radix t.val / 2) < 34 ∧
    Mode44.lp_bytes t.val = ((Wire.profile t).map Codec44.capacity).getD 0 ∧
    Mode65.lp_bytes t.val = ((Wire.profile t).map Wire.capacity).getD 0 := by
  decide +kernel

theorem recognized : ∀ i : Wire.ProfileId,
    0 < radix (Wire.code i).val / 2 ∧ radix (Wire.code i).val / 2 < 2147483648 ∧
    Mode44.width (Wire.code i).val = (Codec44.width i : Int) ∧
    Mode65.width (Wire.code i).val = (Wide.width i : Int) := by
  decide +kernel

#print axioms tagTable
#print axioms recognized
end LatticePost.Reference.CSource
