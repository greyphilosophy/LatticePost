import HintBytes

/-! The complete suffix after the final ok mask. On a rejected attempt
    this theorem places no range requirement on the proposed response. -/
namespace LatticePost.Reference.HintScan
open PointMass
open Classical
noncomputable section

def checks {n m : Nat} (limit gamma beta count : Int) (w : Nat) (lo z : Vec n) (r v : Vec m) :=
  decide (edges limit w lo z ∧ ∀ i, guardAt gamma beta count (r i) (v i))

def out44 (w : Nat) (lo z r v : Sign44.Vector) :=
  suffix (rows := 4) 80 (hints 95232 44 r v) (checks 130993 95232 78 44 w lo z r v)
    (List.ofFn (Reference.Bits.pack (bits := 18) 2304 (Codec44.fields z)))

theorem mode44 (w : Nat) (lo z r v : Sign44.Vector) (seed : Sign44.Seeds) :
    match finish44 w lo z r v seed with
    | none => out44 w lo z r v = List.replicate 2388 0
    | some s => List.ofFn seed ++ out44 w lo z r v = Sign44.Packed.serialize s := by
  rw [finish44]
  by_cases h : edges 130993 w lo z ∧ postcheck 95232 78 44 80 r v <;> simp only [postcheck] at h <;>
    simp only [out44,suffixEq _ _ _ _ (by decide : 4*256 ≤ base32),checks,
    decide_eq_true_eq,postcheck,and_assoc,Nat.reduceMul,h,if_false,forall_const,true_and,if_true,
      List.length_ofFn,Nat.reduceAdd] <;> rfl

def out65 (w : Nat) (lo z : ClassicalGame.Vector) (r v : Image) :=
  suffix (rows := 6) 55 (hints 261888 16 r v) (checks 524091 261888 196 16 w lo z r v)
    (List.ofFn (Reference.Bits.pack (bits := 20) 3200 (Wire.fields z)))

theorem mode65 (w : Nat) (lo z : ClassicalGame.Vector) (r v : Image) (seed : Seeds) :
    match Mode65.finish w lo z r v seed with
    | none => out65 w lo z r v = List.replicate 3261 0
    | some s => List.ofFn seed ++ out65 w lo z r v = Mode65.serialize s := by
  rw [Mode65.finish]
  by_cases h : edges 524091 w lo z ∧ postcheck 261888 196 16 55 r v <;> simp only [postcheck] at h <;>
    simp only [out65,suffixEq _ _ _ _ (by decide : 6*256 ≤ base32),checks,
    decide_eq_true_eq,postcheck,and_assoc,Nat.reduceMul,h,if_false,forall_const,true_and,if_true,
      List.length_ofFn,Nat.reduceAdd] <;> rfl

#print axioms mode44
#print axioms mode65
end
end LatticePost.Reference.HintScan
