import Finish65
import BallArray
import Machine44

/-! Mode 65 array arithmetic. A 1,325-word draw and a 256-byte
    challenge stream can each run short. The caller supplies the
    matrix and short secrets. -/
namespace LatticePost.Reference.Mode65
open PointMass Transform ClassicalGame Classical
open Sign44.Machine (mul centeredEq)
open Wire (Source)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 1400

def pad : Wide.Bundle := fun i _ => ⟨0,Wide.positive i⟩
def bundle (i : Wire.ProfileId) (x : Stream.RandomMask) := (Stream.trade i (x,pad)).2

def offsets (i : Wire.ProfileId) (x : Stream.RandomMask) : Option (Mask (Wide.source i)) :=
  (ScanArray.sample 1280 45 (Wide.source i) (List.ofFn x)).map fun words j =>
    ⟨(words[j.val]?.getD 0) % Wide.source i,Nat.mod_lt _ (Wide.positive i)⟩

theorem offsetsEq (i : Wire.ProfileId) (x : Stream.RandomMask) :
    offsets i x = if Stream.enough (Stream.maskWord i) 1280 x then
      some (bundle i x i) else none := by
  rw [offsets,ScanArray.sampleEq (Wide.positive i),Reference.sample65 i x pad]
  split
  · simp only [Option.map_some]
    apply congrArg some
    funext j
    apply Fin.ext
    simp only [bundle,List.getElem?_map,List.getElem?_ofFn,dif_pos j.isLt,Option.map_some,
      Option.getD_some,Nat.mod_eq_of_lt ((Stream.trade i (x,pad)).2 i j).isLt]
  · rfl

def rowProduct (a : Matrix) (y : ClassicalGame.Vector) (r : Row) : Poly :=
  NTT.inv (fun j => (digits 5).xs.foldr (fun c acc =>
    a (entry r c j) * NTT.ntt (liftPoly (unpack y c)) j + acc) 0)

theorem rowEq (a : Matrix) (y : ClassicalGame.Vector) (r : Row) :
    rowProduct a y r = coeffs a r (ClassicalGame.reduce y) := by
  unfold rowProduct coeffs dot Transform.sample
  simp only [NTT.forwardEq,NTT.inverseEq,reducedPoly]
  rfl

def product (a : Matrix) (y : ClassicalGame.Vector) : Full :=
  fun r j => (rowProduct a y r j).val

theorem productEq (a : Matrix) (y : ClassicalGame.Vector) : product a y = mat a y := by
  funext r j
  rw [product,rowEq,mat]

theorem mulEq (c : Challenge) (nd : (c.val.map Prod.fst).Nodup) (s : Signed) :
    mul (Ball.coeff c.val) s = fun j => center (action s c.val j) := by
  funext j
  rw [Sign44.Machine.mul,Ball.productEq _ nd,liftPoly,centeredEq]

theorem smallEq (c : Challenge) (nd : (c.val.map Prod.fst).Nodup)
    (s : Signed) (hs : Small s) : mul (Ball.coeff c.val) s = action s c.val := by
  rw [mulEq _ nd]
  funext j
  have := actionSmall s hs c j
  unfold center
  omega

def finalize (a : Matrix) (sk : Secrets) (t : Full) (w : Nat)
    (lo y : ClassicalGame.Vector) (v : Seeds) (c : Poly) : Option Signature :=
  let z := fun i => y i + pack (fun col => mul c (sk.s1 col)) i
  let r := flatten (fun row j => product a y row j - mul c (sk.s2 row) j)
  let adjustment := flatten (fun row => mul c (t0 t row))
  finish w lo z r adjustment v

theorem finalizeEq (a : Matrix) (sk : Secrets) (f : Expand)
    (p : Wire.Payload) (x : Mask (Wide.source p.idx)) (v : Seeds)
    (nd : ((f v).val.map Prod.fst).Nodup) :
    let w := Wide.width p.idx
    finalize a sk (relation a sk) w (lower p) (maskAt (w := w) (lower p) x)
      v (Ball.coeff (f v).val) =
      ClassicalGame.check (w := w) a sk f (lower p) x v := by
  have first (col : Column) := smallEq (f v) nd _ (sk.first col)
  have second (row : Row) := smallEq (f v) nd _ (sk.second row)
  have tail (row : Row) := mulEq (f v) nd (t0 (relation a sk) row)
  simp only [finalize,productEq,first,second,tail]
  exact finishEq a sk f p x v

theorem challengeEq (src : Source) (v : Seeds) :
    BallArray.sample 49 207 (Wire.rawBall src v) =
      if Wire.rawBad src v then none else some (Ball.coeff (Wire.rawExpand src v).val) := by
  rw [BallArray.mode65,Wire.rawBad,Wire.rawExpand,Stream.expandTape]
  dsimp only [Ball.view]
  split <;> rename_i h <;> simp [h]

theorem distinct (src : Source) (v : Seeds) (ok : Wire.rawBad src v = false) :
    ((Wire.rawExpand src v).val.map Prod.fst).Nodup := by
  have full : (Stream.sample (Wire.rawBall src v) 248).length = 49 := by
    simpa [Wire.rawBad] using ok
  rw [Wire.rawExpand,Stream.expandTape,dif_pos full]
  dsimp only
  exact (Ball.challenge65 (Wire.rawBall src v) 248).1

#print axioms offsetsEq
#print axioms rowEq
#print axioms finalizeEq
#print axioms challengeEq
#print axioms distinct
end
end LatticePost.Reference.Mode65
