import StreamMoment

/-! Apply the byte bound to the actual fold and average over the shared table. -/
namespace LatticePost.Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

def highByte (j : Byte) := decide (207 < j.val)

theorem rejected (s : Tape) (js : List Byte) (xs : List Term) (cap : xs.length ≤ 49)
    (fail : (js.foldl (insertAt s) xs).length ≠ 49) :
    js.length + xs.length ≤ js.countP highByte + 48 := by
  induction js generalizing xs with
  | nil => simp only [List.foldl_nil] at fail; simp; omega
  | cons j js ih =>
    rw [List.foldl_cons] at fail
    rw [List.countP_cons,List.length_cons]
    have lt : xs.length < 49 := by
      apply Classical.byContradiction
      intro h
      have eq : xs.length = 49 := by omega
      have all := stable s xs eq (j::js)
      rw [List.foldl_cons] at all
      exact fail (congrArg List.length all |>.trans eq)
    have up : (insertAt s xs j).length ≤ 49 := by
      unfold insertAt; split
      · simp only [List.length_cons,List.length_map]; omega
      · exact cap
    have step := ih _ up fail
    unfold insertAt at step
    split at step
    · simp only [List.length_cons,List.length_map] at step
      omega
    · have hh : highByte j = true := by simp only [highByte,decide_eq_true_eq]; omega
      rw [if_pos hh]; omega

abbrev Chunk := Bytes 248
abbrev draws := tuples 248 256
def streams := tab seeds draws
theorem posDraws : 0 < draws.xs.length := by rw [draws,Space.size]; decide +kernel
theorem posStreams : 0 < streams.xs.length := tabPos _ _

def putIndices (e : Aux) (x : Seeds → Chunk) : Aux :=
  {e with draw := fun v => joinBytes (fun i : Fin 8 => e.draw v (Fin.castAdd 248 i)) (x v)}

theorem sameIndices (e : Aux) (x : Seeds → Chunk) (v : Seeds) :
    indices (ballTape (putIndices e x) v) 248 = List.ofFn (x v) := by
  unfold indices
  apply congrArg List.ofFn
  funext i
  have h : 8 + i.val < 256 := by omega
  rw [ballTape,prepend,dif_pos h]
  change joinBytes (n := 8) (fun i : Fin 8 => e.draw v (Fin.castAdd 248 i)) (x v) (Fin.natAdd 8 i) = x v i
  simp only [joinBytes,Fin.addCases_right]

def isMany {n : Nat} (x : Bytes n) := if 200 ≤ (List.ofFn x).countP highByte then 1 else 0
abbrev rare := @isMany 248

theorem baseCap {w k : Nat} (p : Fin w → Bool) (r : Nat) (pos : 0 < r)
    (f : Fin w → Fin k) (unique : ∀ x y, p x → p y → f x = f y → x = y) :
    base p r ≤ w + k*(r-1) := by
  let val := fun x => if p x then 1 else 0
  have h := projection (digits w).xs (digits w).once val (by
    intro x; unfold val; split <;> decide) (digits k) f (by
      intro x y a b
      apply unique x y <;> simp_all [val])
  have eq : (fun x => if p x then r else 1) = (fun x => 1 + val x * (r-1)) := by
    funext x; unfold val; split <;> simp <;> omega
  rw [base,eq,plus,constant,Space.size,Nat.mul_one,← PointMass.scale]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem highCap : base highByte 18 ≤ 1072 := by
  apply baseCap (k := 48) _ _ (by decide) (fun x => ⟨x.val-208,by omega⟩)
  intro x y a b h
  simp only [highByte,decide_eq_true_eq] at a b
  apply Fin.ext
  have e := congrArg Fin.val h
  simp only at e
  omega

theorem manyCount (n : Nat) (cert : 1072^n * 2^321 ≤ 256^n * 18^200) :
    total (tuples n 256).xs isMany * 2^321 ≤ 256^n := by
  refine tailCount highByte 18 (n := n) (k := 200) (bits := 321) (cap := 1072)
    (by decide) highCap cert isMany ?_ ?_
  · intro x; unfold isMany; split <;> decide
  · intro x h; unfold isMany at h; split at h
    · assumption
    · exact False.elim (h rfl)

theorem manyMean (n : Nat) (cert : 1072^n * 2^321 ≤ 256^n * 18^200) :
    avg (tuples n 256).xs (fun x => (Nat.cast (isMany x) : R)) ≤ (Nat.cast (2^321 : Nat) : R)⁻¹ :=
  meanCount (tuples n 256).xs isMany 321 (by rw [Space.size]; exact Nat.pow_pos (by decide))
    (by rw [Space.size]; exact manyCount n cert)

theorem ballArithmetic : 1072^248 * 2^321 ≤ 256^248 * 18^200 := by decide +kernel

theorem hitLe (e : Aux) (x : Seeds → Chunk) (v : Seeds) :
    hitBit (putIndices e x) v ≤ (Nat.cast (rare (x v)) : R) := by
  unfold hitBit
  split
  · rename_i failure
    unfold bad sample at failure
    rw [decide_eq_true_eq,sameIndices] at failure
    have bound := rejected _ _ [] (by decide) failure
    rw [List.length_ofFn,List.length_nil] at bound
    rw [rare,isMany,if_pos (by omega),Semiring.natCast_one]
    exact Preorder.le_refl _
  · exact natPos _

theorem meanBad (e : Aux) :
    (avg streams.xs fun x => (badMean (putIndices e x) : R)) ≤
      (Nat.cast (2^321 : Nat) : R)⁻¹ := by
  unfold badMean
  rw [avgSwap]
  have step (v : Seeds) : (avg streams.xs fun x => (hitBit (putIndices e x) v : R)) ≤
      (Nat.cast (2^321 : Nat) : R)⁻¹ := by
    refine Preorder.le_trans (avgLe _ fun x => hitLe e x v) ?_
    have eq := expose streams draws posDraws v (fun _ y => (Nat.cast (rare y) : R))
    rw [avgConst _ posStreams] at eq
    rw [eq]
    exact manyMean 248 ballArithmetic
  have h := avgLe seeds.xs step
  rw [avgConst _ seedCount] at h
  exact h

theorem numericOverflow {q t k : Nat} (e : Aux) (g : Plan b R q t k)
    (hq : q ≤ 2^125) (ht : t ≤ 2^104) :
    (avg streams.xs fun x => alarmScore (putIndices e x) g) ≤
      Nat.cast t * (Nat.cast (2^321 : Nat) : R)⁻¹ + (Nat.cast (2^918 : Nat) : R)⁻¹ := by
  have h := avgLe streams.xs fun x => overflowBound (putIndices e x) g hq ht
  rw [avgAdd,avgConst _ posStreams,avgMul] at h
  exact Preorder.le_trans h (OrderedAdd.add_le_add
    (OrderedRing.mul_le_mul_of_nonneg_left (meanBad e) (natPos _)) (Preorder.le_refl _))

#print axioms rejected
#print axioms sameIndices
#print axioms ballArithmetic
#print axioms hitLe
#print axioms meanBad
#print axioms numericOverflow
end
end LatticePost.Stream
