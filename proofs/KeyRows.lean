import KeyVectors

/-! Decode the short coefficients and recompute A s1 + s2. The stored
    digits encode eta minus the coefficient in both builds. -/
namespace LatticePost.Reference.CSource.Expansion
open Transform (Poly)
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

section Small44
abbrev B44 := Key.Blocks Key.mode44

def pending44 (b : B44) := split 4 4 shortWord44 (fun j => (b.small j).val)
def matrix44 (a : Sign44.Matrix) (r : Sign44.Row) (c : Sign44.Column) : Poly :=
  fun j => a (Sign44.entry r c j)

def secret44 (b : B44) := Sign44.Security.fromTape (Key.extract b.small)

theorem word44 (b : B44) (ok : Valid b) (i : Fin 2048) :
    shortWord44 (b.small i).val =
      (Transform.residue (((Key.extract b.small i).val : Int) - 2)).val := by
  have e : ((Key.extract b.small i).val : Int) - 2 =
      (2 : Int) - (b.small i).val := Key.centered b.small ok i
  have t : (b.small i).val ≤ 4 := ok i
  rw [shortWord44,Int.ofNat_eq_coe,e,reduceWord _ (by omega) (by omega)]

theorem pending44Eq (b : B44) (ok : Valid b) :
    pending44 b = ready (secret44 b).s1 (secret44 b).s2 := by
  simp only [pending44,split,word44 b ok]
  rfl

theorem bounded44 (sk : Sign44.Secrets) : Polynomial.bounded (Sign44.pack sk.s1) := by
  intro i
  have h := sk.first ⟨i.val/256,by omega⟩ ⟨i.val%256,by omega⟩
  unfold Sign44.pack
  omega

theorem rows44 (a : Sign44.Matrix) (sk : Sign44.Secrets) (r : Sign44.Row) :
    rows (matrix44 a) (ready sk.s1 sk.s2) r =
    Polynomial.words (Sign44.Machine.rowProduct a (Sign44.pack sk.s1) r) := by
  rw [← Polynomial.row44Eq _ _ _ (bounded44 sk),Polynomial.row44]
  simp only [Sign44.unpackPack]
  have lift (c : Sign44.Column) : Polynomial.Reduced (sk.s1 c) := by
    intro j
    have := sk.first c j
    omega
  simp only [rows,ready,Polynomial.forwardEq,fun c => Polynomial.prepareEq _ (lift c)]
  rfl

theorem recompute44 (a : Sign44.Matrix) (b : B44) (ok : Valid b) (i : Fin 1024) :
    recompute (matrix44 a) (pending44 b) i =
      (Key.Import44.rel a (Key.extract b.small) i).val := by
  rw [pending44Eq b ok,recompute,Polynomial.flat,rows44,Sign44.Machine.rowEq]
  exact combineEq _ _

#print axioms pending44Eq
#print axioms recompute44
end Small44

section Small65
abbrev B65 := Key.Blocks Key.mode65

def pending65 (b : B65) := split 5 6 shortWord65 (fun j => (b.small j).val)
def matrix65 (a : PointMass.Matrix) (r : Transform.Row) (c : Transform.Column) : Poly :=
  fun j => a (Transform.entry r c j)

def secret65 (b : B65) := LatticePost.Recovery.secrets (Key.extract b.small)

theorem word65 (b : B65) (ok : Valid b) (i : Fin 2816) :
    shortWord65 (b.small i).val =
      (Transform.residue (((Key.extract b.small i).val : Int) - 4)).val := by
  have e : ((Key.extract b.small i).val : Int) - 4 =
      (4 : Int) - (b.small i).val := Key.centered b.small ok i
  have t : (b.small i).val ≤ 8 := ok i
  rw [shortWord65,Int.ofNat_eq_coe,e,reduceWord _ (by omega) (by omega)]

theorem pending65Eq (b : B65) (ok : Valid b) :
    pending65 b = ready (secret65 b).s1 (secret65 b).s2 := by
  simp only [pending65,split,word65 b ok]
  rfl

theorem bounded65 (sk : ClassicalGame.Secrets) : Polynomial.bounded (ClassicalGame.pack sk.s1) := by
  intro i
  have h := sk.first ⟨i.val/256,by omega⟩ ⟨i.val%256,by omega⟩
  unfold ClassicalGame.pack
  omega

theorem rows65 (a : PointMass.Matrix) (sk : ClassicalGame.Secrets) (r : Transform.Row) :
    rows (matrix65 a) (ready sk.s1 sk.s2) r =
    Polynomial.words (Reference.Mode65.rowProduct a (ClassicalGame.pack sk.s1) r) := by
  rw [← Polynomial.row65Eq _ _ _ (bounded65 sk),Polynomial.row65]
  simp only [ClassicalGame.unpackPack]
  have lift (c : Transform.Column) : Polynomial.Reduced (sk.s1 c) := by
    intro j
    have := sk.first c j
    omega
  simp only [rows,ready,Polynomial.forwardEq,fun c => Polynomial.prepareEq _ (lift c)]
  rfl

theorem recompute65 (a : PointMass.Matrix) (b : B65) (ok : Valid b) (i : Fin 1536) :
    recompute (matrix65 a) (pending65 b) i =
      (Key.Import65.rel a (Key.extract b.small) i).val := by
  rw [pending65Eq b ok,recompute,Polynomial.flat,rows65,Reference.Mode65.rowEq]
  exact combineEq _ _

#print axioms pending65Eq
#print axioms recompute65
end Small65

end
end LatticePost.Reference.CSource.Expansion
