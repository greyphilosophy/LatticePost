import InputWords
import SetupBatch

/-! expand_matrix reads up to 341 disjoint triples from 1,024 bytes.
    A final byte on its own never contributes a candidate. -/
namespace LatticePost.Reference.Setup
open PointMass (Tuple)
open Stream Seeded

abbrev Triple := Fin 16777216
abbrev PolyWords := Tuple 341 16777216

def triple (x y z : Byte) : Triple := ⟨unpack24 x y z,by unfold unpack24; omega⟩

theorem readTriple (x y z : Byte) :
    matrixWord.read (triple x y z) =
      if lt : InputWords.matrix x y z < 8380417 then some ⟨_,lt⟩ else none := by
  simp only [InputWords.threeMasked,matrixWord,triple]

def triples (buf : Bytes 1024) : PolyWords := fun k =>
  triple (buf ⟨3*k.val,by omega⟩) (buf ⟨3*k.val+1,by omega⟩)
    (buf ⟨3*k.val+2,by omega⟩)

theorem loopGuard (k : Nat) : 3*k+2 < 1024 ↔ k < 341 := by omega

theorem independentTail (u v : Bytes 1024)
    (same : ∀ i, i.val < 1023 → u i = v i) : triples u = triples v := by
  funext k
  simp only [triples]
  congr 1 <;> apply same <;> simp only <;> omega

def withTail (x : PolyWords) (tail : Byte) :=
  Stream.first 1024 (prepend (matrixPrefix x) (fun _ => tail))

theorem tripleBytes (x : PolyWords) (tail : Byte) : triples (withTail x tail) = x := by
  funext k
  have point (j : Nat) (hj : j < 3) :
      withTail x tail ⟨3*k.val+j,by omega⟩ = encoded24 (x k) j := by
    simp only [withTail,Stream.first,prepend,dif_pos (by omega : 3*k.val+j < 1023),Stream.matrixPrefix]
    rw [show (3*k.val+j)%3 = j by omega]
    congr 2
    exact Fin.ext (by simp only; omega)
  simp only [triples,show withTail x tail ⟨3*k.val,by omega⟩ = _ from point 0 (by decide),
    point 1 (by decide),point 2 (by decide)]
  exact Fin.ext (round24 _)

theorem allBytes (buf : Bytes 1024) : withTail (triples buf) (buf 1023) = buf := by
  funext j
  by_cases lt : j.val < 1023
  · let k : Fin 341 := ⟨j.val/3,by omega⟩
    have h (t : Nat) (ht : t < 3) :
        encoded24 (triples buf k) t = buf ⟨3*k.val+t,by omega⟩ := by
      rcases show t=0 ∨ t=1 ∨ t=2 by omega with rfl|rfl|rfl <;>
        simp only [encoded24,triples,triple,unpack24,Fin.ext_iff,Nat.reducePow,Nat.add_zero,Nat.div_one] <;> omega
    simp only [withTail,Stream.first,prepend,dif_pos lt,Stream.matrixPrefix]
    change encoded24 (triples buf k) (j.val%3) = _
    rw [h _ (by omega)]
    exact congrArg buf (Fin.ext (by simp only [k]; omega))
  · have eq : j = 1023 := Fin.ext (by change j.val = 1023; omega)
    subst j
    rfl

#print axioms readTriple
#print axioms independentTail
#print axioms tripleBytes
#print axioms allBytes
end LatticePost.Reference.Setup
