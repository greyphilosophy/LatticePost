import StreamGame

/-! Uniform mask words. A failed finite draw is an abort, never a retry. -/
namespace LatticePost.Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

open Seeded.Codec

def residueCodec (w d : Nat) (pos : 0 < d) : Codec w d where
  read x := if x.val / d < w / d then some ⟨x.val % d,Nat.mod_lt _ pos⟩ else none
  write x y := if h : x.val / d < w / d then
      ⟨d * (x.val / d) + y.val, by
        have bound := Nat.mul_le_mul_left d (show x.val / d + 1 ≤ w / d from h)
        rw [Nat.mul_add,Nat.mul_one] at bound
        have := Nat.mul_div_le w d
        omega⟩ else x
  hit := by
    intro x a y ok
    split at ok
    · rename_i h
      simp [h,Nat.mul_add_div pos,Nat.div_eq_of_lt y.isLt,Nat.mod_eq_of_lt y.isLt]
    · contradiction
  undo := by
    intro x a y ok
    split at ok
    · rename_i h
      cases ok
      apply Fin.ext
      simp [h,Nat.mul_add_div pos,Nat.div_eq_of_lt y.isLt,Nat.div_add_mod]
    · contradiction

theorem cutoff (w d : Nat) (pos : 0 < d) (x : Fin w) :
    ((residueCodec w d pos).read x).isSome = true ↔ x.val < w / d * d := by
  simp [residueCodec,Nat.div_lt_iff_lt_mul pos]

def maskWord (i : Wide.Index) := residueCodec (2^32) (Wide.source i) (Wide.positive i)
abbrev RandomMask := Tuple 1325 (2^32)
def maskTapes := tuples 1325 (2^32)
theorem maskPos : 0 < maskTapes.xs.length := by
  rw [maskTapes,Space.size]; exact Nat.pow_pos (by decide)

def enough {w q : Nat} (c : Codec w q) (d : Nat) (x : Tuple n w) : Prop :=
  d ≤ ((asList x).val.filterMap c.read).length

theorem collected {w q : Nat} (c : Codec w q) (x : Tuple n w) (y : Tuple m q)
    (ok : enough c m x) :
    List.ofFn (swapDigits c x y).2 = ((asList x).val.filterMap c.read).take m := by
  change (asList (asTuple (c.perm (asList x,asList y)).2)).val = _
  rw [listTuple]
  have h := c.accepted (asList x).val (asList y).val (by rw [(asList y).property]; exact ok)
  rw [(asList y).property] at h
  exact h

def trade (i : Wide.Index) (p : RandomMask × Wide.Bundle) : RandomMask × Wide.Bundle :=
  let z := swapDigits (maskWord i) p.1 (p.2 i)
  (z.1,replaceAt (B := fun j => Mask (Wide.source j)) p.2 i z.2)

theorem used (i : Wide.Index) (x : RandomMask) (d : Wide.Bundle)
    (ok : enough (maskWord i) 1280 x) :
    List.ofFn ((trade i (x,d)).2 i) =
      ((asList x).val.filterMap (maskWord i).read).take 1280 := by
  simpa only [trade,replaceAt,↓reduceDIte] using collected (maskWord i) x (d i) ok

theorem undoTrade (i : Wide.Index) (p : RandomMask × Wide.Bundle) :
    trade i (trade i p) = p := by
  apply Prod.ext
  · simp [trade,replaceAt,twiceDigits]
  · funext j
    by_cases e : i = j
    · subst j; simp [trade,replaceAt,twiceDigits]
    · simp [trade,replaceAt,e]

theorem maskLaw (i : Wide.Index) (f : Wide.Bundle → R) :
    (avg maskTapes.xs fun x => avg Wide.bundles.xs fun z => f (trade i (x,z)).2) =
      avg Wide.bundles.xs f := by
  rw [rearrange maskTapes Wide.bundles (fun z => f z.2) (trade i) (trade i)
    (undoTrade i) (undoTrade i)]
  exact avgConst maskTapes.xs maskPos (avg Wide.bundles.xs f)

#print axioms cutoff
#print axioms collected
#print axioms used
#print axioms undoTrade
#print axioms maskLaw
end
end LatticePost.Stream
