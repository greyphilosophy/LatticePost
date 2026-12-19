import ChallengeProduct
import FinishModel
import MaskScan
import Byte44

/-! Compose the arithmetic loop models for a single ML-DSA-44 attempt.
    Inputs are a pre-expanded key, the exact mask words and a hash source.
    Function application models reads. The result is an option carrying
    either a retry or the abstract fields sent to the canonical packer. -/
namespace LatticePost.Sign44.Machine
open Transform (F Index Poly)
open ClassicalGame (Signed action liftPoly)
open Reference.NTT (inv ntt pointwise)
open Wire (Source)
open Seeded (Bytes)
noncomputable section

def offsets (i : Profile) (x : RandomMask) : Option (Mask (source i)) :=
  (Reference.sample 1024 45 (source i) (List.ofFn x)).map fun words j =>
    ⟨(words[j.val]?.getD 0) % source i,Nat.mod_lt _ (positive i)⟩

theorem offsetsEq (i : Profile) (x : RandomMask) : offsets i x = sampleWords i x := by
  rw [offsets,Reference.sample44]
  cases sampleWords i x with
  | none => rfl
  | some z =>
    simp only [Option.map_some]
    apply congrArg some
    funext j
    apply Fin.ext
    simp only [List.getElem?_map,List.getElem?_ofFn,dif_pos j.isLt,Option.map_some,
      Option.getD_some,Nat.mod_eq_of_lt (z j).isLt]

def centered (x : F) : Int := if x.val > 4190208 then (x.val : Int) - 8380417 else x.val

theorem centeredEq (x : Int) :
    centered (Transform.residue x) = PointMass.center x := by
  unfold centered Transform.residue PointMass.center
  dsimp only
  split <;> omega

def rowProduct (a : Matrix) (y : Vector) (r : Row) : Poly :=
  inv (fun j => addTerms (fun c =>
    a (entry r c j) * ntt (liftPoly (unpack y c)) j) (PointMass.digits 4).xs)

theorem rowEq (a : Matrix) (y : Vector) (r : Row) :
    rowProduct a y r = coeffs a r (reduce y) := by
  unfold rowProduct coeffs dot sample
  simp only [Reference.NTT.forwardEq,Reference.NTT.inverseEq,reducedPoly]

def matrixProduct (a : Matrix) (y : Vector) : Full :=
  fun r j => (rowProduct a y r j).val

theorem matrixEq (a : Matrix) (y : Vector) : matrixProduct a y = mat a y := by
  funext r j
  rw [matrixProduct,rowEq,mat]

def mul (c : Poly) (s : Signed) : Signed :=
  fun j => centered (pointwise (ntt (liftPoly s)) (ntt c) j)

theorem mulEq (c : Challenge) (nd : (c.val.map Prod.fst).Nodup) (s : Signed) :
    mul (Reference.Ball.coeff c.val) s = fun j => PointMass.center (action s c.val j) := by
  funext j
  rw [mul,Reference.Ball.productEq _ nd,liftPoly,centeredEq]

theorem smallEq (c : Challenge) (nd : (c.val.map Prod.fst).Nodup)
    (s : Signed) (hs : Small s) : mul (Reference.Ball.coeff c.val) s = action s c.val := by
  rw [mulEq _ nd]
  funext j
  have := actionSmall s hs c j
  unfold PointMass.center
  omega

def finish (a : Matrix) (sk : Secrets) (t : Full) (w : Nat)
    (lo y : Vector) (v : Seeds) (c : Poly) : Option Signature :=
  let z := fun i => y i + pack (fun col => mul c (sk.s1 col)) i
  let wv := matrixProduct a y
  let r := flatten (fun row j => wv row j - mul c (sk.s2 row) j)
  let adjust := flatten (fun row => mul c (t0 t row))
  Reference.finish44 w lo z r adjust v

theorem finishEq (a : Matrix) (sk : Secrets) (f : Expand)
    (i : Profile) (msg : Bytes (Codec44.capacity i)) (x : Mask (source i)) (v : Seeds)
    (nd : ((f v).val.map Prod.fst).Nodup) :
    let lo := lower i msg
    finish a sk (relation a sk) (width i) lo (maskAt lo x) v (Reference.Ball.coeff (f v).val) =
      check (w := width i) a sk f lo x v := by
  have left (col : Column) := smallEq (f v) nd _ (sk.first col)
  have right (row : Row) := smallEq (f v) nd _ (sk.second row)
  have tail (row : Row) := mulEq (f v) nd (t0 (relation a sk) row)
  simp only [finish,matrixEq,left,right,tail]
  exact Reference.finishEq a sk f i msg x v

def sampleBall (s : Signs) (x : Chunk) : Option Poly :=
  let out := (List.ofFn x).foldl (Reference.Ball.step 39 217 (sign s)) (Reference.Ball.view [])
  if out.1 = 39 then some out.2 else none

theorem sampleBallEq (s : Signs) (x : Chunk) :
    sampleBall s x = (expand s x).map (fun c => Reference.Ball.coeff c.val) := by
  have h := (Reference.Ball.trace (tau := 39) (n := 217) rfl (sign s) (List.ofFn x) []
    (by simp [Reference.Ball.safe])).2
  rw [sampleBall,← h]
  rw [expand,Reference.Ball.insert44]
  generalize (List.ofFn x).foldl (Reference.Ball.insert 39 217 (sign s)) [] = xs
  dsimp only [Reference.Ball.view]
  split <;> rfl

def challenge (src : Source) (v : Seeds) : Option Poly :=
  let tape := src (false,List.ofFn v)
  sampleBall (Stream.first 8 tape) (fun i => tape (8+i.val))

theorem challengeEq (src : Source) (v : Seeds) :
    challenge src v = (ball src v).map (fun c => Reference.Ball.coeff c.val) :=
  by simp only [challenge,ball,sampleBallEq]

def seedAt (src : Source) (pk : List Stream.Byte) (a : Matrix)
    (i : Profile) (msg : Bytes (Codec44.capacity i)) (x : Mask (source i)) :=
  let y := maskAt (lower i msg) x
  let mu := digestBytes src pk (framed i msg)
  challengeHash src (mu,encode (flatten (matrixProduct a y)))

def trial (a : Matrix) (sk : Secrets) (src : Source) (pk : List Stream.Byte)
    (i : Profile) (msg : Bytes (Codec44.capacity i)) (words : RandomMask) : Result :=
  (offsets i words).bind fun x =>
    let v := seedAt src pk a i msg x
    (challenge src v).map fun c =>
      finish a sk (relation a sk) (width i) (lower i msg) (maskAt (lower i msg) x) v c

private theorem decideTrial (a : Matrix) (sk : Secrets) (src : Source)
    (i : Profile) (msg : Bytes (Codec44.capacity i)) (x : Mask (source i)) (v : Seeds) :
    ((challenge src v).map fun c => finish a sk (relation a sk) (width i)
      (lower i msg) (maskAt (lower i msg) x) v c) =
      report (ball src) v
        (check (w := width i) a sk (extend (ball src)) (lower i msg) x v) := by
  rw [challengeEq]
  cases h : ball src v with
  | none => simp only [report,h,Option.map_none,Option.isSome_none,Bool.false_eq_true,if_false]
  | some c =>
    have nd : (c.val.map Prod.fst).Nodup := by
      unfold ball at h
      dsimp only at h
      exact (Reference.Ball.challenge44 _ _ c h).1
    have eq : extend (ball src) v = c := by simp [extend,h]
    have ok : (((extend (ball src)) v).val.map Prod.fst).Nodup := eq.symm ▸ nd
    have accepted := finishEq a sk (extend (ball src)) i msg x v ok
    dsimp only at accepted
    rw [eq] at accepted
    simp only [report,h,Option.map_some,Option.isSome_some,if_true,accepted]

theorem trialEq (a : Matrix) (sk : Secrets) (src : Source) (pk : List Stream.Byte)
    (i : Profile) (msg : Bytes (Codec44.capacity i)) (words : RandomMask) :
    trial a sk src pk i msg words =
      run a sk (ball src) (byteRequest src pk i msg) (challengeHash src) words := by
  simp only [trial,offsetsEq,decideTrial,seedAt,matrixEq]
  rfl

theorem honest (a : Matrix) (sk : Secrets) (rho : Rho) (src : Source) (f : Expand)
    (agrees : ∀ v c, ball src v = some c → f v = c)
    (i : Profile) (msg : Bytes (Codec44.capacity i)) (x : RandomMask) (s : Signature)
    (ok : trial a sk src (pkBytes rho (compress (relation a sk))) i msg x = some (some s)) :
    (packSig s).length = 2420 ∧
    Recall44.convert (Wire.code i,packSig s) = some (framed i msg,packSig s) ∧
    ordinary a (pkBytes rho (compress (relation a sk))) src f (framed i msg,packSig s) := by
  rw [trialEq] at ok
  exact honestByteJudge a sk rho src f agrees i msg x s ok

#print axioms offsetsEq
#print axioms rowEq
#print axioms mulEq
#print axioms finishEq
#print axioms sampleBallEq
#print axioms trialEq
#print axioms honest
end
end LatticePost.Sign44.Machine
