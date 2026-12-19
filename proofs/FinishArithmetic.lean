import Attempt44

/-! Integer semantics of the guards in reference/checks.h.
    A uint32_t conversion is reduction modulo 2^32. The single masked
    add below includes the borrow bit and the unsigned final addition. -/
namespace LatticePost.Reference
open PointMass

def u32 (x : Int) := x % 4294967296

def subtractQ (a : Int) :=
  let b := u32 (a - 8380417)
  let mask := (u32 (-(b / 2147483648))).toNat
  u32 (b + ((mask &&& 8380417 : Nat) : Int))

theorem subtractEq {a : Int} (lo : 0 ≤ a) (hi : a < 3*8380417) :
    subtractQ a = if a < 8380417 then a else a - 8380417 := by
  unfold subtractQ
  by_cases h : a < 8380417
  · have hb : u32 (a - 8380417) / 2147483648 = 1 := by unfold u32; omega
    simp only [hb,if_pos h]
    rw [show (u32 (-1)).toNat &&& 8380417 = 8380417 by decide +kernel]
    unfold u32; omega
  · have hb : u32 (a - 8380417) / 2147483648 = 0 := by unfold u32; omega
    simp only [hb,if_neg h]
    rw [show (u32 (-0)).toNat &&& 8380417 = 0 by decide +kernel]
    unfold u32; omega

def reduce (x : Int) := subtractQ (subtractQ (x + 8380417))

theorem reduceEq {x : Int} (lo : -8380417 ≤ x) (hi : x < 2*8380417) :
    reduce x = x % 8380417 := by
  unfold reduce
  rw [subtractEq (a := x + 8380417) (by omega) (by omega)]
  split <;> rw [subtractEq (by omega) (by omega)] <;> split <;> omega

theorem unsigned {x w : Int} (lo : -2147483648 ≤ x) (hi : x < 2147483648)
    (width : w ≤ 2147483648) :
    u32 x < w ↔ 0 ≤ x ∧ x < w := by
  unfold u32; omega

def response (limit w lo z : Int) :=
  u32 (z - lo) < w ∧ u32 (z + limit) ≤ 2*limit

theorem responseEq {limit w lo z : Int}
    (lim : 0 < limit ∧ limit ≤ 524091) (size : 0 < w ∧ w ≤ 524091)
    (left : -524091 ≤ lo ∧ lo ≤ 524091) (raw : -8380417 ≤ z ∧ z < 8380417) :
    response limit w lo z ↔ (lo ≤ z ∧ z < lo+w) ∧ (-limit ≤ z ∧ z ≤ limit) := by
  unfold response u32; omega

def highAt (gamma count a : Int) := ((a + gamma - 1) / (2 * gamma)) % count
def lowAt (gamma count a : Int) :=
  let low := a - highAt gamma count a * (2*gamma)
  if low > 4190208 then low - 8380417 else low

def guardAt (gamma beta count r v : Int) : Prop :=
  u32 (lowAt gamma count (reduce r) + gamma - beta - 1) < 2*(gamma-beta)-1 ∧
  u32 (v + gamma - 1) < 2*gamma-1

def hinted (gamma count r v : Int) :=
  decide (highAt gamma count (reduce (reduce r + v)) ≠ highAt gamma count (reduce r))

def admissible (r v : Int) :=
  -8380417 ≤ r ∧ r < 2*8380417 ∧ -4190208 ≤ v ∧ v ≤ 4190208

theorem high44 (x : Int) :
    highAt 95232 44 (x % 8380417) = Sign44.high x := by
  unfold highAt Sign44.high; omega
theorem high65 (x : Int) :
    highAt 261888 16 (x % 8380417) = LatticePost.high x := by
  unfold highAt LatticePost.high; omega

theorem guard44 {r v : Int} (ok : admissible r v) :
    guardAt 95232 78 44 r v ↔
      (-95154 < Sign44.lowPart r ∧ Sign44.lowPart r < 95154) ∧
      (-95232 < v ∧ v < 95232) := by
  obtain ⟨lo,hi,vl,vh⟩ := ok
  unfold guardAt lowAt Sign44.lowPart
  rw [reduceEq lo hi,high44 r]
  unfold u32 Sign44.high
  dsimp only
  split <;> split <;> omega

theorem guard65 {r v : Int} (ok : admissible r v) :
    guardAt 261888 196 16 r v ↔
      (-261692 < lowPart r ∧ lowPart r < 261692) ∧
      (-261888 < v ∧ v < 261888) := by
  obtain ⟨lo,hi,vl,vh⟩ := ok
  unfold guardAt lowAt lowPart
  rw [reduceEq lo hi,high65 r]
  unfold u32 high
  dsimp only
  split <;> split <;> omega

private theorem shifted {r v : Int} (ok : admissible r v) :
    reduce (reduce r + v) = (r+v) % 8380417 := by
  obtain ⟨lo,hi,vl,vh⟩ := ok
  rw [reduceEq lo hi,reduceEq (by omega) (by omega)]
  omega

theorem hint44 {r v : Int} (ok : admissible r v) :
    hinted 95232 44 r v = decide (Sign44.high (r + v) ≠ Sign44.high r) := by
  unfold hinted
  rw [shifted ok]
  simp only [reduceEq ok.1 ok.2.1,high44]

theorem hint65 {r v : Int} (ok : admissible r v) :
    hinted 261888 16 r v = decide (high (r + v) ≠ high r) := by
  unfold hinted
  rw [shifted ok]
  simp only [reduceEq ok.1 ok.2.1,high65]

#print axioms subtractEq
#print axioms reduceEq
#print axioms responseEq
#print axioms guard44
#print axioms guard65
#print axioms hint44
#print axioms hint65
end LatticePost.Reference
