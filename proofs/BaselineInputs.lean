import BaselineDecision

/-! Identify the product distributions of the two published games,
    including the change of coordinates on the public matrix. -/
namespace LatticePost.Baseline
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open FullColumn

def block (a : Matrix) (row : Row) (c : Column) : Poly :=
  fun i => a (entry row c i)

def mapMatrix (f : Poly → Poly) (a : Matrix) : Matrix := fun i =>
  f (block a ⟨i.val/1280,by omega⟩ ⟨i.val%1280/256,by omega⟩) ⟨i.val%256,by omega⟩

theorem mapBlock (f : Poly → Poly) (a : Matrix) (row : Row) (c : Column) :
    block (mapMatrix f a) row c = f (block a row c) := by
  funext j
  have h₁ : (⟨(entry row c j).val/1280,by omega⟩ : Row) = row := by
    apply Fin.ext; simp only [entry]; omega
  have h₂ : (⟨(entry row c j).val%1280/256,by omega⟩ : Column) = c := by
    apply Fin.ext; simp only [entry]; omega
  have h₃ : (⟨(entry row c j).val%256,by omega⟩ : Index) = j := by
    apply Fin.ext; simp only [entry]; omega
  change mapMatrix f a (entry row c j) = _
  rw [mapMatrix,h₁,h₂,h₃]

abbrev ntt := mapMatrix transform

theorem matrixRound (a : Matrix) : mapMatrix inverse (ntt a) = a := by
  apply matrixExt
  intro row c j
  exact congrFun ((mapBlock inverse (ntt a) row c).trans
    ((congrArg inverse (mapBlock transform a row c)).trans (inverseForward _))) j

theorem nttRound (a : Matrix) : ntt (mapMatrix inverse a) = a := by
  apply matrixExt
  intro row c j
  exact congrFun ((mapBlock transform _ row c).trans
    ((congrArg transform (mapBlock inverse a row c)).trans (forwardInverse _))) j

theorem matrixMean (f : Matrix → R) :
    (avg setups.xs fun a => f (ntt a)) = avg setups.xs f := by
  have eq := permSum (permute ntt (mapMatrix inverse) matrixRound nttRound
    setups.xs setups.once setups.all) f
  simp only [sum,List.map_map] at eq
  unfold avg
  apply congrArg (fun x : R => Fractions.inv setups.xs.length * x)
  exact eq

abbrev Secret := Tuple 1280 9
abbrev ErrorVec := Tuple 1536 9
def secrets5 := tuples 1280 9
def errors6 := tuples 1536 9

def join (s : Secret) (e : ErrorVec) : Witness := fun i =>
  if h : i.val < 1280 then s ⟨i.val,h⟩ else e ⟨i.val-1280,by omega⟩

def splitKey (v : Witness) : Secret × ErrorVec :=
  (fun i => v ⟨i.val,by omega⟩,fun i => v ⟨1280+i.val,by omega⟩)

theorem joinSplit (x : Witness) : join (splitKey x).1 (splitKey x).2 = x := by
  funext i
  unfold splitKey join
  split
  · rfl
  · exact congrArg x (by apply Fin.ext; simp only; omega)

theorem splitJoin (v : Secret × ErrorVec) : splitKey (join v.1 v.2) = v := by
  apply Prod.ext
  · funext i
    simp only [splitKey,join,dif_pos i.isLt]
  · funext i
    simp only [splitKey,join,dif_neg (show ¬ 1280+i.val < 1280 by omega)]
    exact congrArg v.2 (by apply Fin.ext; simp only; omega)

theorem firstCoeff (s : Secret) (e : ErrorVec) (c : Column) (i : Index) :
    (Recovery.secrets (join s e)).s1 c i = ((s (maskIndex c i)).val : Int) - 4 := by
  change ((join s e (⟨(maskIndex c i).val,by omega⟩ : Fin 2816)).val : Int) - 4 = _
  simp only [join,dif_pos (maskIndex c i).isLt]

theorem secondCoeff (s : Secret) (e : ErrorVec) (row : Row) (i : Index) :
    (Recovery.secrets (join s e)).s2 row i = ((e (output row i)).val : Int) - 4 := by
  let k : Fin 2816 := ⟨1280+256*row.val+i.val,by omega⟩
  change ((join s e k).val : Int) - 4 = _
  have he : (⟨k.val-1280,by omega⟩ : Fin 1536) = output row i := by
    apply Fin.ext; simp only [k,output]; omega
  rw [join,dif_neg (show ¬ k.val < 1280 by simp only [k]; omega),he]

theorem independent (f : Witness → R) :
    (avg secrets5.xs fun s => avg errors6.xs fun e => f (join s e)) =
      avg witnesses.xs f := by
  let move := fun x : Witness × (Secret × ErrorVec) => (join x.2.1 x.2.2,splitKey x.1)
  have twice (x) : move (move x) = x := by simp only [move,joinSplit,splitJoin]
  have eq := rearrange witnesses (product secrets5 errors6) (fun p => f p.1) move move twice twice
  have nz : 0 < witnesses.xs.length := secretCount
  have pos : 0 < (product secrets5 errors6).xs.length := by
    rw [(product secrets5 errors6).size]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  simp only [move,avgConst _ pos,avgConst _ nz] at eq
  rw [productMean] at eq
  exact eq

def realInput (f : Test R) :=
  avg setups.xs fun a => avg secrets5.xs fun s => avg errors6.xs fun e =>
    f (ntt a) (Recovery.sampleRelation (ntt a) (join s e))

def randomInput (f : Test R) :=
  avg setups.xs fun a => avg Ordinary.columns.xs (f (ntt a))

theorem realEq (f : Test R) : realInput f = structured f := by
  have step (a : Matrix) := independent (fun x => f a (Recovery.sampleRelation a x))
  unfold realInput structured
  simp only [step]
  rw [avgSwap (tuples 2816 9).xs]
  exact matrixMean (fun a => avg witnesses.xs fun x => f a (Recovery.sampleRelation a x))

theorem randomEq (f : Test R) : randomInput f = uniform f :=
  matrixMean (fun a => avg Ordinary.columns.xs (f a))

#print axioms matrixRound
#print axioms nttRound
#print axioms matrixMean
#print axioms firstCoeff
#print axioms secondCoeff
#print axioms independent
#print axioms realEq
#print axioms randomEq
end
end LatticePost.Baseline
