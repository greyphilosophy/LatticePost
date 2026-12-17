import Rank44
import Adaptive44

/-! Bound the largest commitment atom, allowing all 33 profiles and
arbitrary shifts after the uniform expanded matrix has been revealed. -/

namespace LatticePost.Sign44
open PointMass
open Transform (F Index Poly transform inverse forwardInverse transformSub injective residue)
open ClassicalGame (boundSum)
open Classical
open scoped Lean.Grind
noncomputable section

variable {w : Nat}

def start (lo : Vec 1024) : Mask 8380417 := fun i => residue (lo i - 78)

def translate (lo : Vector) (x : Mask w) :=
  fun i => residue (lo i - 78 + (x i).val)

private theorem polySub (lo : Vec 1024) (x : Mask w) (c : Column) :
    maskPoly x c = fun i => maskPoly (translate lo x) c i - maskPoly (start lo) c i := by
  funext i
  apply Fin.ext
  simp only [maskPoly, translate, start, residue, Fin.sub_def]
  omega

private theorem coeffSub (a : Matrix) (r : Row) (lo : Vec 1024) (x : Mask w) :
    coeffs a r x = fun i => coeffs a r (translate lo x) i - coeffs a r (start lo) i := by
  apply injective
  funext j
  unfold coeffs
  rw [transformSub,forwardInverse,forwardInverse,forwardInverse]
  exact congrFun (dotSub a r _ _ _ (polySub lo x)) j

private theorem highShift (v b c : F) (h : v = b - c) :
    high (b.val : Int) = high ((v.val : Int) + c.val) := by
  subst v
  unfold high
  simp only [Fin.sub_def]
  omega

theorem translatedHigh (a : Matrix) (lo : Vec 1024) (x : Mask w) (i : Fin 1024) :
    high (image a (translate lo x) i) =
      high (image a x i + image a (start lo) i) := by
  unfold image
  exact highShift _ _ _ (congrFun (coeffSub a _ lo x) _)

set_option exponentiation.threshold 8000

/-- Number of masks mapping directly to the selected commitment, before any
    signing checks. Only the input mask is translated in this definition. -/
noncomputable def hits (w : Nat) (a : Matrix) (lo : Vec 1024) (target : Image) : Nat := by
  classical
  exact total (tuples 1024 w).xs (fun x =>
    bit (∀ i, high (image a (translate lo x) i) = target i))

theorem hitsEq (a : Matrix) (lo : Vec 1024) (target : Image) (hw : 0 < w) :
    hits w a lo target = mass (box w hw).draws ((box w hw).image a)
      (image a (start lo)) target := by
  classical
  unfold hits mass
  change total (tuples 1024 w).xs _ = total (tuples 1024 w).xs
    (fun x => bit (∀ i, high (image a x i + image a (start lo) i) = target i))
  apply congrArg (total (tuples 1024 w).xs)
  funext x
  simp only [translatedHigh]

def target (x : Input) : Image := fun j => (x.2 j).val

theorem encodeHit (v : Image) (x : Input) (h : encode v = x.2) :
    ∀ i, high (v i) = target x i := by
  intro i
  have eq := congrArg Fin.val (congrFun h i)
  simp only [encode,high] at eq
  unfold target high
  omega

def selected (a : Matrix) (i : Profile) :=
  hitsAt a { (worstAt a).1 with idx := i } (worstAt a).2
abbrev familyBox (i : Profile) := box (source i) (positive i)

theorem selectedHit (a : Matrix) (i : Profile) :
    selected a i ^ 2 * (offsets i).xs.length ^ 2 ≤
      proximity (familyBox i) a * bundles.xs.length ^ 2 := by
  let m := (worstAt a).1
  let x := (worstAt a).2
  let test := fun d : Mask (source i) => bit ((m.mu,encode (image a (draw m.lo d))) = x)
  have le : total (offsets i).xs test ≤ hits (source i) a m.lo (target x) := by
    unfold hits offsets
    apply monotone
    intro d
    unfold test bit
    split
    · rename_i e
      exact Nat.le_of_eq (if_pos (encodeHit _ x (congrArg Prod.snd e))).symm
    · exact Nat.zero_le _
  have eq : selected a i * (offsets i).xs.length =
      bundles.xs.length * total (offsets i).xs test := marginal i test
  rw [← Nat.mul_pow, eq, Nat.mul_pow, Nat.mul_comm]
  apply Nat.mul_le_mul_right
  rw [hitsEq _ _ _ (positive i)] at le
  exact Nat.le_trans (Nat.pow_le_pow_left le 2) (translated _ _ _ _)

def sMin := 667^4
def numerator := (q + r*sMin)^256
def denominator := (q*sMin)^256

private theorem boxDraws {w : Nat} (hw : 0 < w) : (box w hw).draws = (tuples 1024 w).xs := rfl

private theorem close (i : Profile) :
    total setups.xs (proximity (familyBox i)) * denominator ≤
      (offsets i).xs.length^2 * setups.xs.length * numerator := by
  let b := familyBox i
  have small : source i ≤ 8380417 := Nat.le_trans (sizes i).2.2.2 (by decide)
  have h := averageClose (pairs b.draws) setups.xs 256 sMin q r b.zeros
    (fun p a => closePair (b.image a) p) b.size
    (sourceCountAt 667 b (sizes i).2.2.1 (boxDraws (positive i)) (maskRank small))
    (matrixCount b (matrixRank (positive i)))
  rw [pairLength] at h
  rw [← show b.draws = (offsets i).xs from boxDraws (positive i)]
  exact h

private theorem oneWidth (i : Profile) :
    total setups.xs (fun a => selected a i ^ 2) * denominator ≤
      setups.xs.length * bundles.xs.length^2 * numerator := by
  have pos : 0 < (offsets i).xs.length := by
    rw [(offsets i).size]; exact Nat.pow_pos (positive i)
  have h := monotone setups.xs (fun a => selectedHit a i)
  rw [← scale,← scale] at h
  apply Nat.le_of_mul_le_mul_right (c := (offsets i).xs.length^2) _ (Nat.pow_pos pos)
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ h)
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (close i))
  have order (x y z t : Nat) : x*y*z*t = y*t*z*x := by ac_rfl
  exact Nat.le_of_eq (order _ _ _ _)

theorem numeric : (2^2280 : Nat)^2 * (33*numerator) < denominator := by decide +kernel

/-- A single uniform-setup bound even if the strategy picks a profile,
    endpoints, digest and target after seeing the expanded matrix. -/
theorem averagePeak :
    total setups.xs peak * 2^2280 < setups.xs.length * bundles.xs.length := by
  have pos : 0 < setups.xs.length := by rw [setups.size]; exact Nat.pow_pos (by decide)
  have cover (a : Matrix) :
      peak a ^ 2 ≤ total (digits 33).xs (fun i => selected a i ^ 2) :=
    termLe (digits 33).xs (fun i => selected a i ^ 2) ((digits 33).all (worstAt a).1.idx)
  refine strictAverage (Nat.mul_pos pos nonempty) ?_ numeric
  apply Nat.le_trans (Nat.mul_le_mul_right _ (squareSum setups.xs peak))
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (monotone setups.xs cover)))
  rw [commute, Nat.mul_assoc _ _ denominator, scale (digits 33).xs]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (boundSum (digits 33).xs _ _ oneWidth))
  rw [(digits 33).size,Nat.mul_pow,Nat.pow_two setups.xs.length]
  have order (x y z t : Nat) : x*(y*(x*z*t)) = x*x*z*(y*t) := by ac_rfl
  exact Nat.le_of_eq (order _ _ _ _)

#print axioms translatedHigh
#print axioms numeric
#print axioms averagePeak

end
end LatticePost.Sign44
