import RecoveryLayout

/-! Executable refinement for differential checks. Accumulate one natural
    number in place of nested byte functions. Preserve the exact first
    failure and the order of every observed decision, including on error. -/
namespace LatticePost.Reference.CSource.Recovery
open Radix
open Wire (ProfileId value emit)
open Seeded (Bytes)

private abbrev Acc := Option Nat × List Decision
private def pack {b : Nat} (r : Result b) : Acc :=
  (r.1.map value,r.2.reverse)

private def advance (limit k w : Nat) (z : Int) (r : Acc) : Acc :=
  match r.1 with
  | none => r
  | some a =>
    let m := magnitude z
    let pre := Decision.zero (decide (m = 0)) :: .negative (decide (z < 0)) :: r.2
    if reject m k w then (none, if m = 0 then pre else .outside true :: pre)
    else
      let v := firstCarry z m k w + k*a
      (if v < limit then some v else none,
        .overflow (decide (¬ v < limit)) :: .positive (decide (z > 0)) :: .outside false :: pre)

private theorem packStep {b w : Nat} (i : ProfileId) (hw : 0 < w)
    (bound : w*Wide.halfRadix i < 4294967296) (z : Int) (hz : z.natAbs < 2147483648)
    (a : Bytes b) (ds : List Decision) :
    let q := step (Wire.radix i) w z a
    pack (b := b) (q.1,ds ++ q.2) =
      advance (256^b) (Wire.radix i) w z (some (value a),ds.reverse) := by
  cases h : reject (magnitude z) (Wire.radix i) w with
  | true =>
    simp only [pack,step,advance,h,if_true]
    by_cases zero : magnitude z = 0 <;> simp [zero]
  | false =>
    have validZ := (testExact z hz bound).mp h
    let d : Fin (Wire.radix i) := ⟨Radix.carry (Wide.halfRadix i) w z,(carryLaw hw validZ).2.1⟩
    have eq : firstCarry z (magnitude z) (Wire.radix i) w = d.val :=
      digitExact z hz hw (widthCap i) validZ
    have law := multiplyLaw d a
    have fits : d.val + Wire.radix i * value a < 256^b ↔ (multiply d a).2.val = 0 := by
      rw [← law]
      constructor
      · intro lt
        apply Classical.byContradiction
        intro nz
        have := Nat.mul_le_mul_left (256^b) (show 1 ≤ (multiply d a).2.val by omega)
        omega
      · intro e
        simpa [e] using Wire.valueBound (multiply d a).1
    simp only [pack,step,advance,h,Bool.false_eq_true,if_false,eq,bytesExact a d (widthCap i),fits]
    by_cases ok : (multiply d a).2.val = 0
    · rw [ok,Nat.mul_zero,Nat.add_zero] at law
      simp [ok,law]
    · simp [ok]

private theorem packScan {b w n : Nat} (i : ProfileId) (hw : 0 < w)
    (bound : w*Wide.halfRadix i < 4294967296) (z : Fin n → Int) (hz : ∀ j, (z j).natAbs < 2147483648) :
    pack (scan b (Wire.radix i) w z) =
      (List.ofFn z).foldr (advance (256^b) (Wire.radix i) w) (some 0,[]) := by
  induction n with
  | zero =>
    have zero : value (fun _ : Fin b => (0 : Stream.Byte)) = 0 := by
      induction b with
      | zero => rfl
      | succ b ih => rw [value,ih]; simp
    simp [scan,pack,zero]
  | succ n ih =>
    let zs : Fin n → Int := fun j => z j.succ
    rw [scan,List.ofFn_succ,List.foldr_cons,← ih zs (fun j => hz j.succ)]
    cases eq : scan b (Wire.radix i) w zs with
    | mk oa ds =>
      cases oa with
      | none => rfl
      | some a => exact packStep i hw bound _ (hz 0) a ds

def fastDecode (m : Mode) (i : ProfileId) (xs : List Stream.Byte) : Result (capacity m i) :=
  let r := (List.ofFn (response m xs)).foldr
    (advance (256^capacity m i) (Wire.radix i) (span m i)) (some 0,[])
  (r.1.map (emit 256 (by decide) (capacity m i)), r.2.reverse)

@[csimp] theorem useFastDecode : decode = fastDecode := by
  funext m i xs
  rw [settings,fastDecode,← packScan i (widths m i).1 (widths m i).2.1 _ (signedRange m xs)]
  cases scan (capacity m i) (Wire.radix i) (span m i) (response m xs) with
  | mk oa ds =>
    cases oa <;> simp [pack,Wire.emitRead]

#print axioms useFastDecode
end LatticePost.Reference.CSource.Recovery
