import PolyWords

/-! Bit reversal, the running power, and every store to the root table. -/
namespace LatticePost.Reference.CSource.Polynomial
open Transform

def read (a : Array Nat) (j : Nat) : Nat := a[j]?.getD 0

def reverseBits (i : Nat) : Nat → Nat
  | 0 => 0
  | b+1 => reverseStep i b (reverseBits i b)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem reverseEq : ∀ i : Index, reverseBits i.val 8 = rev 8 i.val := by decide +kernel

theorem nonzero : ∀ i : Index, NTT.table i.val ≠ 0 := by decide +kernel

def roots : Nat → Nat × Array Nat
  | 0 => (1,Array.replicate 256 0)
  | n+1 =>
    let s := roots n
    (powerStep s.1,s.2.setIfInBounds (reverseBits n 8) s.1)

theorem rootsPrefix (n : Nat) (hn : n ≤ 256) :
    (roots n).1 = ((1753 : F)^n).val ∧ (roots n).2.size = 256 ∧
    ∀ i : Index, i.val < n → read (roots n).2 (rev 8 i.val) = ((1753 : F)^i.val).val := by
  induction n with
  | zero => exact ⟨rfl,by simp [roots],by intro i h; omega⟩
  | succ n ih =>
    obtain ⟨power,size,prior⟩ := ih (by omega)
    have step (x : F) : powerStep x.val = (x * 1753).val := mulF x 1753
    have bit := reverseEq ⟨n,hn⟩
    have bound := (rev_ok ⟨n,hn⟩).1
    dsimp only at bit bound
    simp only [roots,power,step,bit,Array.size_setIfInBounds,size]
    refine ⟨?_,trivial,?_⟩
    · rw [Lean.Grind.Semiring.pow_succ]
    intro i lt
    unfold read
    rw [Array.getElem?_setIfInBounds, size, if_pos bound]
    by_cases e : n = i.val
    · simp [e]
    have diff : rev 8 n ≠ rev 8 i.val := by
      intro eq
      have h := congrArg (rev 8) eq
      exact e ((rev_ok ⟨n,hn⟩).2.symm.trans (h.trans (rev_ok i).2))
    rw [if_neg diff]
    exact prior i (by omega)

def rootTable := (roots 256).2

theorem rootEq (i : Nat) (hi : i < 256) :
    read rootTable i = (NTT.table i).val := by
  let j : Index := ⟨rev 8 i,(rev_ok ⟨i,hi⟩).1⟩
  have eq : rev 8 j.val = i := (rev_ok ⟨i,hi⟩).2
  have h := (rootsPrefix 256 (by decide)).2.2 j j.isLt
  rw [eq] at h
  exact h

#print axioms rootEq
#print axioms nonzero
end LatticePost.Reference.CSource.Polynomial
