import PutField
import Machine65

/-! Four little-endian octets per private mask word. No discarded
    bits or unused tail, in either direction. -/
namespace LatticePost.Reference.InputWords
open Stream (Byte)
open Seeded (Bytes)
open PointMass (Tuple)

def join3 (x y : Byte) (z : Nat) := x.val ||| (y.val <<< 8) ||| (z <<< 16)

theorem three (x y : Byte) (z : Nat) :
    join3 x y z = x.val + 256*(y.val + 256*z) := by
  rw [join3,Nat.or_assoc,show 16=8+8 by rfl,Nat.shiftLeft_add,
    ← Nat.shiftLeft_or_distrib,← Bits.join (bits := 8) y,← Bits.join (bits := 8) x]

def matrix (x y z : Byte) := join3 x y (z.val &&& 127)

theorem threeMasked (x y z : Byte) : matrix x y z = Stream.unpack24 x y z % 8388608 := by
  rw [matrix,three,show 127=2^7-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
  unfold Stream.unpack24
  change _+256*(_+256*(z.val%128)) = _
  omega

def join4 (x y z t : Byte) := join3 x y z.val ||| (t.val <<< 24)

theorem four (x y z t : Byte) :
    join4 x y z t = x.val + 256*(y.val + 256*(z.val + 256*t.val)) := by
  rw [join4,join3,Nat.or_assoc,Nat.or_assoc,show 24=8+16 by rfl,Nat.shiftLeft_add,
    ← Nat.shiftLeft_or_distrib,← Bits.join (bits := 8) z]
  rw [← Nat.or_assoc]
  exact three x y (z.val+256*t.val)

abbrev Word := Fin (2^32)

def word (x y z t : Byte) : Word :=
  ⟨join4 x y z t,by rw [four]; change _ < 4294967296; omega⟩

def part (x : Word) (j : Nat) : Byte := Fin.ofNat 256 (x.val / 2^(8*j))

theorem splitJoin (x y z t : Byte) :
    part (word x y z t) 0 = x ∧ part (word x y z t) 1 = y ∧
    part (word x y z t) 2 = z ∧ part (word x y z t) 3 = t := by
  simp only [part,word,four,Fin.ext_iff,Fin.ofNat,Nat.reduceMul,Nat.reducePow]
  omega

theorem joinSplit (x : Word) : word (part x 0) (part x 1) (part x 2) (part x 3) = x := by
  have h : x.val < 4294967296 := x.isLt
  simp only [part,word,four,Fin.ext_iff,Fin.ofNat,Nat.reduceMul,Nat.reducePow]
  omega

variable {n : Nat}

def read (b : Bytes (4*n)) : Tuple n (2^32) := fun i =>
  word (b ⟨4*i.val,by omega⟩) (b ⟨4*i.val+1,by omega⟩)
    (b ⟨4*i.val+2,by omega⟩) (b ⟨4*i.val+3,by omega⟩)

def write (x : Tuple n (2^32)) : Bytes (4*n) := fun j =>
  part (x ⟨j.val/4,by omega⟩) (j.val%4)

theorem readWrite (x : Tuple n (2^32)) : read (write x) = x := by
  funext i
  have pos (k : Nat) (hk : k < 4) :
      write x ⟨4*i.val+k,by omega⟩ = part (x i) k := by
    unfold write
    dsimp only
    rw [show (4*i.val+k)%4=k by omega]
    congr 2
    exact Fin.ext (by simp only; omega)
  exact (congrArg (fun a => word a _ _ _) (pos 0 (by decide))).trans (by
    rw [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),joinSplit])

theorem writeRead (b : Bytes (4*n)) : write (read b) = b := by
  funext j
  let i : Fin n := ⟨j.val/4,by omega⟩
  have h : ∀ k : Nat, ∀ hk : k < 4,
      part (read b i) k = b ⟨4*i.val+k,by omega⟩ := by
    intro k hk
    unfold read
    have s := splitJoin (b ⟨4*i.val,by omega⟩) (b ⟨4*i.val+1,by omega⟩)
      (b ⟨4*i.val+2,by omega⟩) (b ⟨4*i.val+3,by omega⟩)
    rcases show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega with rfl|rfl|rfl|rfl
    · exact s.1
    · exact s.2.1
    · exact s.2.2.1
    · exact s.2.2.2
  change part (read b i) (j.val%4) = _
  rw [h _ (by omega)]
  exact congrArg b (Fin.ext (by simp only [i]; omega))

#print axioms threeMasked
#print axioms readWrite
#print axioms writeRead
end LatticePost.Reference.InputWords
