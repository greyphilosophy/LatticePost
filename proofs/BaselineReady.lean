import BaselineSetup

/-! The probability of successful setup is positive. Bound all 30 matrix
    buffers and all 11 short-polynomial buffers at the selected key. -/
namespace LatticePost.Baseline
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open FullColumn

open QuantumTarget
open scoped Classical
variable {w q k : Nat}

private theorem atLeast (xs : List X) (f : X → R) (pos : ∀ x, 0 ≤ f x)
    (i : X) (mem : i ∈ xs) : f i ≤ sum xs f := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    change f i ≤ f x + sum xs f
    rcases List.mem_cons.mp mem with eq|h
    · rw [eq]
      have := sumPos xs f pos
      grind
    · have := ih h
      have := pos x
      grind

def misses (c : Codec w q) (x : Fin k → Tuple n w) : R :=
  sum (digits k).xs fun i => Nat.cast (fails c 256 (x i))

theorem missesBound (c : Codec w q) (x : Fin k → Tuple n w) :
    (0:R) ≤ misses c x ∧ ((¬∀ i, enough c 256 (x i)) → (1:R) ≤ misses c x) := by
  constructor
  · exact sumPos _ _ fun _ => natPos _
  · intro h
    obtain ⟨i,bad⟩ := Classical.not_forall.mp h
    have v := atLeast (digits k).xs (fun i => (Nat.cast (fails c 256 (x i)) : R))
      (fun _ => natPos _) i ((digits k).all i)
    dsimp only at v
    rw [(fails_iff c 256 _).mpr bad,Semiring.natCast_one] at v
    exact v

theorem batchBound (c : Codec w q) (nz : 0 < w) (δ : R)
    (tail : avg (tuples n w).xs (fun x => (Nat.cast (fails c 256 x) : R)) ≤ δ)
    [Inhabited (Tuple n w)] :
    avg (tab (digits k) (tuples n w)).xs (misses c) ≤ Nat.cast k * δ := by
  let s := tab (digits k) (tuples n w)
  have pos : 0 < (tuples n w).xs.length := by rw [Space.size]; exact Nat.pow_pos nz
  have step (i : Fin k) := lookupMean s (tuples n w) (tabPos _ _) pos i
    (fun x => (Nat.cast (fails c 256 x) : R))
  unfold misses
  rw [avgSum]
  have bnd := sumLe (digits k).xs (a := fun i => avg s.xs fun z =>
    (Nat.cast (fails c 256 (z i)) : R)) (b := fun _ => δ) (fun i => by dsimp only; rw [step i]; exact tail)
  rw [copies,(digits k).size] at bnd
  exact bnd

theorem readyBound :
    (1:R) - good R ≤ 30 * eps R 582 + 11 * eps R 280 := by
  have single (a : MatrixTape) (s : ShortTape) :
      1 - killed (completeSetup a s) (1:R) ≤ misses matrixWord a + misses shortWord s := by
    obtain ⟨p,m⟩ := missesBound (R := R) matrixWord a
    obtain ⟨q,n⟩ := missesBound (R := R) shortWord s
    unfold killed completeSetup
    split
    · grind
    · rename_i fail
      by_cases h : ∀ i, enough matrixWord 256 (a i)
      · have := n (fun y => fail ⟨h,y⟩)
        grind
      · have := m h
        grind
  have h := avgLe matrixTapes.xs fun a => avgLe shortTapes.xs (single a)
  have na : 0 < matrixTapes.xs.length := tabPos _ _
  have ns : 0 < shortTapes.xs.length := tabPos _ _
  simp only [avgSub,avgConst _ na,avgConst _ ns,avgAdd] at h
  have ma := batchBound (k := 30) (n := 341) matrixWord (by decide) (eps R 582) matrixTail
  have sm := batchBound (k := 11) (n := 1000) shortWord (by decide) (eps R 280) shortTail
  rw [← Semiring.ofNat_eq_natCast 30] at ma
  rw [← Semiring.ofNat_eq_natCast 11] at sm
  exact Preorder.le_trans h (OrderedAdd.add_le_add ma sm)

theorem tiny {k d : Nat} (h : d ≤ 2^k) :
    eps R k * (Nat.cast d : R) ≤ 1 := by
  have z := OrderedRing.mul_le_mul_of_nonneg_left (natLe (R := R) h) (nonnegInv (2^k))
  rw [cancelInv _ (Nat.pow_pos (by decide))] at z
  exact z

theorem readyPos : 0 < good R := by
  have m := tiny (R := R) (show 128 ≤ 2^582 by decide +kernel)
  have s := tiny (R := R) (show 128 ≤ 2^280 by decide +kernel)
  rw [← Semiring.ofNat_eq_natCast 128] at m s
  have := readyBound (R := R)
  have h : (0:R) < 1 := OrderedRing.zero_lt_one
  grind

theorem actualReady :
    sampleRaw (fun pad _ _ _ key => killed (ready pad key) (1:R)) = good R := by
  have h := conditioned (fun _ _ _ _ => (1:R))
  have rawPos : 0 < rawRoots.xs.length := tabPos _ _
  have smallPos : 0 < shorts.xs.length := tabPos _ _
  have matrixPos : 0 < matrices.xs.length := tabPos _ _
  simpa only [sampleRaw,avgConst _ rawPos,avgConst _ pos32,avgConst _ smallPos,
    avgConst _ matrixPos,avgConst _ posPads,Semiring.mul_one] using h

theorem conditionalEq (coins : Space X m) (aux : X → Aux) (g : Wire.Strategy b R r t) :
    (good R)⁻¹ * boundedGame coins aux (publicClient g) = Strong.ordinaryRate coins aux g := by
  rw [jointSuccess,← Semiring.mul_assoc,Field.inv_mul_cancel (by
    have := readyPos (R := R); grind : good R ≠ 0),Semiring.one_mul]

#print axioms missesBound
#print axioms batchBound
#print axioms readyBound
#print axioms readyPos
#print axioms actualReady
#print axioms conditionalEq
end
end LatticePost.Baseline
