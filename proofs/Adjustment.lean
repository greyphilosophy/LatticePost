import ActionLaw

/-! Bounds on the centered adjustment before testing the hint budget.
    A row may occupy any injectively indexed part of the low column. -/
namespace LatticePost.Completion
open PointMass
open Transform (Index)
open ClassicalGame (Term action)
open scoped Lean.Grind
set_option maxHeartbeats 700000
variable {N : Nat}

def adjusted (idx : Index → Fin N) (j : Index) (ts : List Term) (x : Tuple N 8192) :=
  center (action (lowPoly idx x) ts j)

theorem actionBound (idx : Index → Fin N) (j : Index) (ts : List Term)
    (x : Tuple N 8192) : (action (lowPoly idx x) ts j).natAbs ≤ 4096*ts.length := by
  induction ts with
  | nil => simp [action]
  | cons e ts ih =>
    rw [actionCons,List.length_cons]
    have small := (x (idx (posAt j e.1.val))).isLt
    unfold shiftOne
    dsimp only [lowPoly]
    split <;> omega

theorem adjustedEq (idx : Index → Fin N) (j : Index) (ts : List Term) (len : ts.length ≤ 49)
    (x : Tuple N 8192) : adjusted idx j ts x = action (lowPoly idx x) ts j := by
  have := actionBound idx j ts x
  unfold adjusted center
  omega

theorem transfer (idx : Index → Fin N) (inj : ∀ a b, idx a = idx b → a = b) (j : Index)
    (ts : List Term) (nd : (ts.map Prod.fst).Nodup) (len : ts.length ≤ 49)
    (f : Int → Nat) (l r : Nat)
    (bound : (l : Int) * signed (ts.map (negative j)) (fun z => (f z : Int)) ≤
      (r : Int) * 8192^ts.length) :
    l * total (tuples N 8192).xs (fun x => f (adjusted idx j ts x)) ≤ 8192^N * r := by
  let T := total (tuples N 8192).xs (fun x => f (action (lowPoly idx x) ts j))
  let S := signed (ts.map (negative j)) (fun z => (f z : Int))
  have law : (8192 : Int)^ts.length * T = 8192^N*S := actionLaw idx inj j ts nd f
  have main : (l : Int) * T ≤ 8192^N * (r : Int) := by
    apply Int.le_of_mul_le_mul_left _ (Int.pow_pos (m := ts.length) (n := 8192) (by decide))
    calc
      _ = l * ((8192 : Int)^ts.length * T) := by ac_rfl
      _ = 8192^N * (l*S) := by rw [law]; ac_rfl
      _ ≤ 8192^N * (r * 8192^ts.length) :=
        Int.mul_le_mul_of_nonneg_left bound (Int.le_of_lt (Int.pow_pos (by decide)))
      _ = _ := by ac_rfl
  simp only [adjustedEq _ _ _ len]
  have e : (↑(l*T) : Int) ≤ ↑(8192^N*r) := by
    rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_pow]
    exact main
  exact Int.ofNat_le.mp e

def estimates {X : Type} (xs : List X) (v : X → Int) (γ M P : Nat) : Prop :=
  (total xs (fun x => (v x).natAbs) ≤ xs.length * M) ∧
  10^11 * total xs (fun x => bit (γ ≤ (v x).natAbs)) ≤ xs.length * P

theorem tailDef (γ : Nat) : (fun z : Int => (↑(bit (γ ≤ z.natAbs)) : Int)) = tailEvent γ := by
  funext z
  unfold tailEvent bit
  split <;> rfl

theorem adjust44 (idx : Index → Fin N) (inj : ∀ a b, idx a = idx b → a = b)
    (j : Index) (ts : List Term) (nd : (ts.map Prod.fst).Nodup) (len : ts.length = 39) :
    estimates (tuples N 8192).xs (adjusted idx j ts) 95232 11799 1 := by
  have b := bounds44 (ts.map (negative j)) (by rw [List.length_map,len])
  have h := transfer idx inj j ts nd (by omega)
  rw [estimates,(tuples N 8192).size]
  constructor
  · rw [← Nat.one_mul (total _ _)]
    apply h Int.natAbs 1 11799
    rw [len,Int.natCast_one,Int.one_mul]
    exact Int.le_of_lt b.1
  · apply h (fun z => bit (95232 ≤ z.natAbs)) (10^11) 1
    rw [len,tailDef,Int.natCast_one,Int.one_mul,Int.natCast_pow]
    exact Int.le_of_lt b.2

theorem adjust65 (idx : Index → Fin N) (inj : ∀ a b, idx a = idx b → a = b)
    (j : Index) (ts : List Term) (nd : (ts.map Prod.fst).Nodup) (len : ts.length = 49) :
    estimates (tuples N 8192).xs (adjusted idx j ts) 261888 13222 0 := by
  have b := bounds65 (ts.map (negative j)) (by rw [List.length_map,len])
  have h := transfer idx inj j ts nd (by omega)
  rw [estimates,(tuples N 8192).size]
  constructor
  · rw [← Nat.one_mul (total _ _)]
    apply h Int.natAbs 1 13222
    rw [len,Int.natCast_one,Int.one_mul]
    exact Int.le_of_lt b.1
  · apply h (fun z => bit (261888 ≤ z.natAbs)) (10^11) 0
    rw [tailDef,Int.natCast_zero,Int.zero_mul]
    exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) b.2

#print axioms adjustedEq
#print axioms transfer
#print axioms adjust44
#print axioms adjust65
end LatticePost.Completion
