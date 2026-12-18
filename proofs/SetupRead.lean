import MatrixLoad

/-! Ideal short-vector setup uses a fixed 500-byte prefix per
    polynomial. This describes the mathematical input experiment.
    The reference signer receives an already expanded provider key. -/
namespace LatticePost.Reference.Setup
open Stream Seeded
open PointMass (Tuple)

def short44 : Codec 16 5 where
  read x := if x.val < 15 then some ⟨4-x.val%5,by omega⟩ else none
  write x y := ⟨5*(x.val/5%3)+(4-y.val),by omega⟩
  hit := by
    intro x a y _
    simp only
    split
    · congr 1; apply Fin.ext; simp only; omega
    · omega
  undo := by
    intro x a y h
    split at h
    · cases h; apply Fin.ext; simp only; omega
    · contradiction

theorem short44Value (x : Fin 16) (y : Fin 5) :
    short44.read x = some y ↔ x.val < 15 ∧ (y.val : Int)-2 = 2-(x.val%5 : Nat) := by
  simp only [short44]
  split <;> simp [Fin.ext_iff] <;> omega

theorem short65Value (x : Fin 16) (y : Fin 9) :
    shortWord.read x = some y ↔ x.val < 9 ∧ (y.val : Int)-4 = 4-(x.val : Int) := by
  simp only [shortWord]
  split <;> simp [Fin.ext_iff] <;> omega

def digitsAt (b : Bytes 500) : Tuple 1000 16 := fun i =>
  let x := (b ⟨i.val/2,by omega⟩).val
  if i.val%2 = 0 then Fin.ofNat 16 x else Fin.ofNat 16 (x/16)

theorem digitsRound (x : Tuple 1000 16) : digitsAt (Stream.shortPrefix x) = x := by
  funext i
  simp only [digitsAt,Stream.shortPrefix,packed]
  split
  · have e : (⟨2*(i.val/2),by omega⟩ : Fin 1000) = i := Fin.ext (by simp only; omega)
    rw [e]
    exact Fin.ext (by simp only [Fin.ofNat]; omega)
  · have e : (⟨2*(i.val/2)+1,by omega⟩ : Fin 1000) = i := Fin.ext (by simp only; omega)
    rw [e]
    exact Fin.ext (by simp only [Fin.ofNat]; omega)

theorem bytesRound (b : Bytes 500) : Stream.shortPrefix (digitsAt b) = b := by
  funext i
  have e : (⟨2*i.val/2,by omega⟩ : Fin 500) = i := Fin.ext (by simp only; omega)
  have f : (⟨(2*i.val+1)/2,by omega⟩ : Fin 500) = i := Fin.ext (by simp only; omega)
  simp only [Stream.shortPrefix,digitsAt,e,f,if_pos (by omega : 2*i.val%2 = 0),
    if_neg (by omega : ¬ (2*i.val+1)%2 = 0),packed,Fin.ofNat,Fin.ext_iff]
  omega

def shortInputs (p : Nat) (src : Wire.Source) (seed : ShortSeed) : Batch p 1000 16 :=
  fun i => digitsAt (Stream.first 500 (src (false,List.ofFn seed ++ [Fin.ofNat 256 i.val,0])))

theorem addressShort65 (src : Wire.Source) (seed : ShortSeed) (i : Fin 11) :
    shortInputs 11 src seed i =
      digitsAt (Stream.first 500 (src (Wire.render (.short seed i)))) := by
  simp only [shortInputs,Wire.render,Wire.shortBytes,Fin.ofNat,
    Nat.mod_eq_of_lt (by omega : i.val < 256)]

#print axioms short44Value
#print axioms short65Value
#print axioms digitsRound
#print axioms bytesRound
end LatticePost.Reference.Setup
