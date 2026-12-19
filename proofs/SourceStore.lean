import SourceFor
import SourceWords
import ScanArray

/-! Each masked OR visits an existing cell, wraps exactly as specified,
    and leaves the allocation size unchanged. -/
namespace LatticePost.Reference.CSource
open CValue

theorem maskedEq (value skips j : Nat) (take : Bool) :
    masked value (ScanBits.flag take) skips j =
      value &&& ScanBits.mask (take && (skips == j)) := by
  by_cases h : skips = j
  · rw [masked,decide_eq_true h,beq_iff_eq.mpr h]
    cases take <;> rfl
  · have no : (skips == j) = false := by simp [h]
    rw [masked,decide_eq_false h,no]
    cases take <;> rfl

theorem bumpEq {skips : Nat} (room : skips+1 < base32) (take : Bool) :
    bump skips (ScanBits.flag take) = skips+(1-ScanBits.flag take) := by
  have one : ScanBits.flag take ≤ 1 := by cases take <;> decide
  rw [bump,subExact (by decide) one,add32]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) room)

theorem addressEq {z extra i j : Nat} (room : i+1 < base32)
    (mem : j ∈ destinations z extra i) : address i j = i-j ∧ address i j < z := by
  rw [(innerEq room _ _).1] at mem
  obtain ⟨le,lt⟩ := MaskWrites.address mem
  rw [address,subExact (Nat.lt_trans (Nat.lt_succ_self _) room) le]
  exact ⟨rfl,lt⟩

def store (i skips value take : Nat) (out : Array Nat) (j : Nat) :=
  let k := address i j
  out.setIfInBounds k (ScanArray.get out k ||| masked value take skips j)

theorem storeSafe {z extra i j : Nat} (room : i+1 < base32)
    (mem : j ∈ destinations z extra i) (skips value take : Nat)
    (out : Array Nat) (size : out.size = z) :
    address i j < out.size ∧ (store i skips value take out j).size = z :=
  ⟨by rw [size]; exact (addressEq room mem).2,by simp [store,size]⟩

private theorem foldOnMem {A : Type} {f g : A → Nat → A} {js : List Nat} {init : A}
    (eq : ∀ j ∈ js, ∀ a, f a j = g a j) : js.foldl f init = js.foldl g init := by
  induction js generalizing init with
  | nil => rfl
  | cons j js ih =>
    simp only [List.foldl_cons,eq j (by simp)]
    exact ih (fun k h => eq k (List.mem_cons_of_mem _ h))

theorem storesEq {z extra i : Nat} (room : i+1 < base32) (skips value : Nat)
    (take : Bool) (js : List Nat) (mem : ∀ j ∈ js, j ∈ destinations z extra i)
    (out : Array Nat) :
    js.foldl (store i skips value (ScanBits.flag take)) out =
      js.foldl (ScanArray.write i skips value take) out := by
  apply foldOnMem
  intro j h a
  unfold store ScanArray.write
  simp only [maskedEq,(addressEq room (mem j h)).1]

#print axioms maskedEq
#print axioms bumpEq
#print axioms storeSafe
#print axioms storesEq
end LatticePost.Reference.CSource
