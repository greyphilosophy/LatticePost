import WriterStep
import PackedLoops

/-! Execute the stores in increasing field order. Carry both the final
    memory and the byte positions visited, with repetitions. -/
namespace LatticePost.Reference.CSource.Writer
open Seeded (Bytes)

def digits {n : Nat} (bits : Nat) (xs : Fin n → Nat) : PointMass.Tuple n (2^bits) :=
  fun j => Fin.ofNat (2^bits) (xs j)

def execute (base bits : Nat) : {n : Nat} → (Fin n → Nat) → Nat → Memory → Memory × List Nat
  | 0, _, _, a => (a,[])
  | _+1, xs, i, a =>
    let rest := execute base bits (fun j => xs j.succ) (i+1) (run base i bits (xs 0) a)
    (rest.1, (addresses i bits (xs 0)).map (base+·) ++ rest.2)

theorem locations {n : Nat} (base bits i : Nat) (xs ys : Fin n → Nat) (a b : Memory) :
    (execute base bits xs i a).2 = (execute base bits ys i b).2 := by
  induction n generalizing i a b with
  | zero => rfl
  | succ n ih =>
    simp only [execute,ordered i bits (xs 0) (ys 0)]
    rw [ih _ _ _ _ _]

theorem access {bits n i b : Nat} (ok : Bits.supported bits)
    (fit : (i+n)*bits ≤ 8*b) (size : 8*b < 2^32) (base : Nat)
    (xs : Fin n → Nat) (a : Memory) (k : Nat) :
    (k ∈ (execute base bits xs i a).2 → base ≤ k ∧ k < base+b) ∧
    ((k < base ∨ base+b ≤ k) → (execute base bits xs i a).1 k = a k) := by
  induction n generalizing i a with
  | zero => simp [execute]
  | succ n ih =>
    have next : (i+1+n)*bits ≤ 8*b := by rwa [Nat.add_right_comm,Nat.add_assoc]
    have step : i*bits+bits ≤ 8*b := by
      rw [← Nat.succ_mul]
      exact Nat.le_trans (Nat.mul_le_mul_right bits (by omega)) next
    have bound (j : Nat) (touch : j ∈ addresses i bits (xs 0)) : j < b :=
      Bits.accessBound (Bits.widthBound ok i).1 step
        ((footprint ok (by omega) _ _).mp touch)
    have tail := ih next (fun j => xs j.succ) (run base i bits (xs 0) a)
    simp only [execute,List.mem_append,List.mem_map]
    constructor
    · rintro (⟨j,h,rfl⟩|h)
      · have := bound j h
        omega
      · exact tail.1 h
    · intro out
      rw [tail.2 out]
      apply unchanged
      intro j mem
      have := bound j mem
      omega

theorem executeEq {bits n i : Nat} (ok : Bits.supported bits) (fit : (i+n)*bits < 2^32)
    (base j : Nat) (xs : Fin n → Nat) (a : Memory) :
    ((execute base bits xs i a).1 (base+j)).val =
      (a (base+j)).val ||| Bits.byteAt (Wire.value (digits bits xs) <<< (i*bits)) j := by
  induction n generalizing i a with
  | zero => simp [execute,Wire.value,Bits.byteAt]
  | succ n ih =>
    have next : (i+1+n)*bits < 2^32 := by rwa [Nat.add_right_comm,Nat.add_assoc]
    have off := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right bits (Nat.le_add_right i (n+1))) fit
    simp only [execute]
    rw [ih next,runEq ok off,Bits.pieceEq _ _ _ _ (Bits.widthBound ok i).2,
      Nat.or_assoc,← Bits.orByte]
    change _ ||| Bits.byteAt (((digits bits xs 0).val <<< (i*bits)) |||
      (Wire.value (Radix.tail (digits bits xs)) <<< ((i+1)*bits))) j =
      _ ||| Bits.byteAt (((digits bits xs 0).val +
        2^bits * Wire.value (Radix.tail (digits bits xs))) <<< (i*bits)) j
    rw [Bits.join,Nat.shiftLeft_or_distrib,← Nat.shiftLeft_add,Nat.succ_mul,Nat.add_comm bits]

def slice (base b : Nat) (a : Memory) : Bytes b := fun j => a (base+j.val)

def cleared (base b : Nat) (a : Memory) := ∀ j : Fin b, a (base+j.val) = 0

theorem encode {bits n : Nat} (ok : Bits.supported bits) (fit : n*bits < 2^32)
    (base b : Nat) (xs : Fin n → Nat) (a : Memory) (zero : cleared base b a) :
    slice base b (execute base bits xs 0 a).1 = Bits.pack b (digits bits xs) := by
  rw [Bits.packEq ok]
  funext j
  apply Fin.ext
  rw [slice,executeEq ok (by rwa [Nat.zero_add]),zero j,Nat.zero_mul,Nat.shiftLeft_zero,
    Fin.val_zero,Nat.zero_or,Bits.byteAt,Nat.pow_mul]
  rfl

#print axioms locations
#print axioms access
#print axioms executeEq
#print axioms encode
end LatticePost.Reference.CSource.Writer
