import Machine65
import Geometric65
import ExpansionTables

/-! Finite private masks for the 65-mode job. The buffer itself supplies
    all offsets. The auxiliary bundle is used only for counting. -/
namespace LatticePost.Completion.Mode65
open PointMass Transform ClassicalGame Classical
open Stream (enough RandomMask maskTapes maskWord trade)
open Wide (bundles)
noncomputable section
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 90000

def good (i : Wide.Index) (x : RandomMask) := enough (maskWord i) 1280 x
def kept (i : Wide.Index) := total maskTapes.xs (fun x => bit (good i x))

theorem usable (i : Wide.Index) : kept i ≤ maskTapes.xs.length := by
  apply Nat.le_trans _ (Nat.le_of_eq (Nat.mul_one _))
  rw [← constant]
  apply monotone
  intro x; unfold bit; split <;> decide

theorem retained (i : Wide.Index) :
    maskTapes.xs.length * (2^309-1) ≤ kept i * 2^309 := by
  let miss := fun x : RandomMask => Stream.fails (maskWord i) 1280 x
  have tail : total maskTapes.xs miss * 2^309 ≤ maskTapes.xs.length := by
    rw [maskTapes.size]
    refine Stream.tailCount (Stream.miss (maskWord i)) 294 (n := 1325) (k := 46)
      (bits := 309) (by decide) (Stream.maskCap i) (by decide +kernel) _ ?_ ?_
    · intro x; dsimp only [miss,Stream.fails]; split <;> decide
    · intro x h
      have t := Stream.accounting (maskWord i) (List.ofFn x)
      rw [List.length_ofFn] at t
      dsimp only [miss,Stream.fails,Stream.asList] at h
      split at h
      · omega
      · exact False.elim (h rfl)
  have partition : kept i + total maskTapes.xs miss = maskTapes.xs.length := by
    rw [kept,← PointMass.plus,← Nat.mul_one maskTapes.xs.length,← constant]
    apply congrArg (total maskTapes.xs)
    funext x
    simp only [bit,good,enough,miss,Stream.fails]
    split <;> split <;> omega
  omega

theorem wordLaw (i : Wide.Index) (test : Option (Mask (Wide.source i)) → Nat) :
    total maskTapes.xs (fun x => test (Reference.Mode65.offsets i x)) * bundles.xs.length =
    total maskTapes.xs (fun x => total bundles.xs (fun d =>
      test (if enough (maskWord i) 1280 x then some (d i) else none))) := by
  let wt := fun p : RandomMask × Wide.Bundle =>
    test (if enough (maskWord i) 1280 p.1 then some (p.2 i) else none)
  have perm := Reference.Setup.exchange maskTapes bundles (trade i) (Stream.undoTrade i) wt
  refine Eq.trans ?_ perm
  rw [scale]
  apply congrArg (total maskTapes.xs)
  funext x
  rw [Nat.mul_comm, ← constant]
  apply congrArg (total bundles.xs)
  funext d
  simp only [wt, Reference.Mode65.offsetsEq,Reference.Mode65.bundle,trade,Sign44.enoughSwap,
    replaceAt,↓reduceDIte]
  split
  · rename_i ok
    rw [Sign44.acceptedSwap _ _ _ (d i) ok]
  · rfl

def lookup (a : Matrix) (sk : Secrets) (f : Expand) (m : Wide.Msg) (h : Oracle)
    (d : Wide.Bundle) := (Wide.honest a sk f).check m d (h (Wide.point a m d))

def fromWords (a : Matrix) (sk : Secrets) (f : Expand) (m : Wide.Msg) (h : Oracle)
    (x : RandomMask) : Option (Option Signature) :=
  (Reference.Mode65.offsets m.idx x).map fun z =>
    check (w := Wide.width m.idx) a sk f m.lo z
      (h (m.mu,ClassicalGame.encode (image a (draw m.lo z))))

theorem finiteLaw (a : Matrix) (sk : Secrets) (f : Expand) (m : Wide.Msg)
    (h : Oracle) (test : Option (Option Signature) → Nat) :
    total maskTapes.xs (fun x => test (fromWords a sk f m h x)) * bundles.xs.length =
    total maskTapes.xs (fun x => total bundles.xs (fun d =>
      test (if enough (maskWord m.idx) 1280 x then some (lookup a sk f m h d) else none))) := by
  refine Eq.trans (wordLaw m.idx (fun o => test (o.map fun z =>
    check (w := Wide.width m.idx) a sk f m.lo z
      (h (m.mu,ClassicalGame.encode (image a (draw m.lo z))))))) ?_
  apply congrArg (total maskTapes.xs)
  funext x
  apply congrArg (total bundles.xs)
  funext d
  split <;> rfl

#print axioms retained
#print axioms wordLaw
#print axioms finiteLaw
end
end LatticePost.Completion.Mode65
