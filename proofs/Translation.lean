import MatrixRank

/-!
Connect the output translation in the count to a shift of the input masks.
The target lower endpoints may be chosen arbitrarily for each matrix.
-/
namespace LatticePost.Transform
open LatticePost.PointMass
open scoped Lean.Grind
variable {w : Nat}

def residue (v : Int) : F := ⟨(v % 8380417).toNat, by omega⟩

def start (lo : Vec 1280) : Mask 8380417 := fun i => residue (lo i - 196)

/-- Sampling starts at the lower endpoint of the target interval minus β.
    The offset is already uniform on the full expanded interval. -/
def draw (lo : Vec 1280) (x : Mask w) : Mask 8380417 :=
  fun i => residue (lo i - 196 + (x i).val)

private theorem polySub (lo : Vec 1280) (x : Mask w) (c : Column) :
    maskPoly x c = fun i => maskPoly (draw lo x) c i - maskPoly (start lo) c i := by
  funext i
  apply Fin.ext
  simp only [maskPoly, draw, start, residue, Fin.sub_def]
  omega

private theorem coeffSub (a : Matrix) (r : Row) (lo : Vec 1280) (x : Mask w) :
    coeffs a r x = fun i => coeffs a r (draw lo x) i - coeffs a r (start lo) i := by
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

theorem translatedHigh (a : Matrix) (lo : Vec 1280) (x : Mask w) (i : Fin 1536) :
    high (image a (draw lo x) i) =
      high (image a x i + image a (start lo) i) := by
  unfold image
  exact highShift _ _ _ (congrFun (coeffSub a _ lo x) _)

set_option exponentiation.threshold 8000

/-- Number of masks mapping directly to the selected commitment, before any
    signing checks. Only the input mask is translated in this definition. -/
noncomputable def hits (w : Nat) (a : Matrix) (lo : Vec 1280) (target : Image) : Nat := by
  classical
  exact total (tuples 1280 w).xs (fun x =>
    bit (∀ i, high (image a (draw lo x) i) = target i))

theorem hitsEq (a : Matrix) (lo : Vec 1280) (target : Image) (hw : 0 < w) :
    hits w a lo target = mass (box w hw).draws ((box w hw).image a)
      (image a (start lo)) target := by
  classical
  unfold hits mass
  change total (tuples 1280 w).xs _ = total (tuples 1280 w).xs
    (fun x => bit (∀ i, high (image a x i + image a (start lo) i) = target i))
  apply congrArg (total (tuples 1280 w).xs)
  funext x
  simp only [translatedHigh]

/-- Common denominator for the three profiles, as in PointMass.chosen. -/
noncomputable def selected (pick : Matrix → Profile) (lo : Matrix → Vec 1280)
    (target : Matrix → Image) (a : Matrix) : Nat :=
  match pick a with
  | .bytes160 => hits 524483 a (lo a) (target a) * (262437^1280 * 175089^1280)
  | .bytes320 => hits 262437 a (lo a) (target a) * (524483^1280 * 175089^1280)
  | .bytes413 => hits 175089 a (lo a) (target a) * (524483^1280 * 262437^1280)

private theorem boxLength (hw : 0 < w) : (box w hw).draws.length = w^1280 :=
  (tuples 1280 w).size

theorem selectedEq (pick : Matrix → Profile) (lo : Matrix → Vec 1280)
    (target : Matrix → Image) :
    selected pick lo target =
      chosen (box 524483 (by decide)) (box 262437 (by decide)) (box 175089 (by decide)) pick
        (fun a => image a (start (lo a))) target := by
  funext a
  unfold selected chosen
  rw [boxLength, boxLength, boxLength, hitsEq a (lo a) (target a) (by decide : 0 < 175089),
    hitsEq a (lo a) (target a) (by decide : 0 < 262437),
    hitsEq a (lo a) (target a) (by decide : 0 < 524483)]
  cases pick a <;> rfl

/-- Section 4 for direct input intervals. The caller may choose the profile,
    the lower endpoint of every interval and the desired high digits as
    arbitrary functions of the expanded matrix. All mask offsets are uniform. -/
theorem intervalPointMass (pick : Matrix → Profile) (lo : Matrix → Vec 1280)
    (target : Matrix → Image) :
    total (tuples 7680 8380417).xs (selected pick lo target) * 2^2303 <
      8380417^7680 * (524483^1280 * (262437^1280 * 175089^1280)) := by
  rw [selectedEq]
  exact expandedPointMass _ _ _

#print axioms translatedHigh
#print axioms intervalPointMass
end LatticePost.Transform
