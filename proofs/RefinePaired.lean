import RefineFinish

/-! Compare ordered byte accesses, keeping all repeated reads and writes.
    This projection hides values and makes no timing claim. -/
namespace LatticePost.Reference.CSource.Refine
open Typed
open Recovery (Mode Buffer)
open HintLoop (Layout params Residual)
open Candidate (Vector)
set_option maxHeartbeats 1600000

theorem pairedHints {p : Layout} (valid : p.valid) (q : Addr)
    (h g : Wire.Sparse.Bits p.rows) (a b : Writer.Memory) (n : Nat) (le : n ≤ p.rows*256) :
    accesses (hintOps p q h a n) = accesses (hintOps p q g b n) := by
  induction n with
  | zero => rfl
  | succ i ih =>
    simp only [hintOps,accessesAppend,ih (by omega),hintStep,changeTrace,HintLoop.order valid,
      HintLoop.endEq valid (i := i) le,accesses]

theorem pairedMask (q : Addr) (x y : Bool) (xs ys : Buffer) (len : xs.length = ys.length) :
    accesses (maskOps x q xs) = accesses (maskOps y q ys) := by
  induction xs generalizing q ys with
  | nil => cases ys <;> simp_all [maskOps]
  | cons v xs ih =>
    cases ys with
    | nil => simp at len
    | cons w ys =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [maskOps,accessesAppend,pair,accesses,ih _ ys len]

theorem pairedTail {p : Layout} (valid : p.valid) (q : Addr)
    (h g : Wire.Sparse.Bits p.rows) (a b : Chunk) (x y : Bool) :
    accesses (tailBytes p q h a x) = accesses (tailBytes p q g b y) := by
  simp only [tailBytes,accessesAppend]
  rw [pairedHints valid q h g _ (line b q) _ (Nat.le_refl _)]
  exact congrArg (_ ++ ·) (pairedMask _ _ _ _ _ (by simp [HintLoop.bytes]))

theorem pairedFinish (m : Mode) (work : Addr) (a b u v : Chunk) (i j : Nat)
    (lo z lo' z' : Vector m) (r s r' s' : Residual m) :
    accesses (finishing m work a u i lo z r s) =
      accesses (finishing m work b v j lo' z' r' s') := by
  simp only [finishing,suffixOps,accessesAppend]
  congr 1
  exact congr (congrArg List.append (sameAccesses _ _ _ _ _ _ _))
    (pairedTail (shape m).1 _ _ _ _ _ _ _)

#print axioms pairedHints
#print axioms pairedMask
#print axioms pairedFinish
end LatticePost.Reference.CSource.Refine
