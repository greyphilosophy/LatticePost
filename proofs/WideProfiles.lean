import Simulator

/-!
One adaptive strategy can use any of 33 widths under a single expanded key.
Take a dependent product of offset spaces so every path has the same
denominator. Only the requested coordinate is used on each fresh draw.
-/
namespace LatticePost.Wide
open PointMass Transform ClassicalGame
open Classical
noncomputable section
set_option exponentiation.threshold 8000

abbrev Index := Fin 33
def halfRadix (i : Index) := if i.val = 32 then 256 else i.val + 1
def width (i : Index) := 524091 / halfRadix i
def source (i : Index) := width i + 392

theorem sizes : ∀ i : Index, 0 < width i ∧ width i * halfRadix i ≤ 524091 ∧
    2439 ≤ source i ∧ source i ≤ 524483 := by decide +kernel

theorem positive (i : Index) : 0 < source i := Nat.lt_of_lt_of_le (by decide) (sizes i).2.2.1

abbrev Bundle := (i : Index) → Mask (source i)
abbrev offsets (i : Index) := tuples 1280 (source i)
private theorem existsBundle : ∃ n, 0 < n ∧ Nonempty (Space Bundle n) :=
  productsExist (B := fun i => Mask (source i)) (m := fun i => source i ^ 1280)
    (digits 33) offsets (fun i _ => ⟨0,positive i⟩)

def count := choose existsBundle
def bundles : Space Bundle count := choice (choose_spec existsBundle).2
theorem nonempty : 0 < bundles.xs.length := bundles.size.symm ▸ (choose_spec existsBundle).1

private def swapAt (i : Index) (p : Bundle × Mask (source i)) : Bundle × Mask (source i) :=
  (replaceAt (B := fun j => Mask (source j)) p.1 i p.2, p.1 i)

private theorem swapTwice (i : Index) (p : Bundle × Mask (source i)) :
    swapAt i (swapAt i p) = p := by
  apply Prod.ext
  · funext j
    by_cases e : i = j
    · subst j; simp [swapAt,replaceAt]
    · simp [swapAt,replaceAt,e]
  · simp [swapAt,replaceAt]

/-- Swapping the selected vector with an independent uniform vector
    gives the exact marginal without enumerating the other coordinates. -/
theorem marginal (i : Index) (test : Mask (source i) → Nat) :
    total bundles.xs (fun d => test (d i)) * (offsets i).xs.length =
      bundles.xs.length * total (offsets i).xs test := by
  have h := reindex (product bundles (offsets i)) (swapAt i) (swapAt i)
    (swapTwice i) (swapTwice i) (fun p => test p.2)
  simp only [prodSum,swapAt,constant,← scaleL] at h
  rw [Nat.mul_comm]
  exact h

structure Msg where
  idx : Index
  lo : Vec 1280
  mu : Digest

def point (a : Matrix) (m : Msg) (d : Bundle) : Input :=
  (m.mu,encode (image a (draw m.lo (d m.idx))))

def hitsAt (a : Matrix) (m : Msg) (x : Input) :=
  total bundles.xs (fun d => bit (point a m d = x))

private theorem maximumAt (a : Matrix) :
    ∃ z : Msg × Input, ∀ m x, hitsAt a m x ≤ hitsAt a z.1 z.2 := by
  let dummy : Msg × Input := (⟨0,fun _ => 0,fun _ => 0⟩,fun _ => 0,fun _ => 0)
  obtain ⟨z,hz⟩ := boundedMaximum (fun z : Msg × Input => hitsAt a z.1 z.2)
    (bundles.xs.length * 1) (fun _ => boundSum _ _ _ (fun _ => by unfold bit; split <;> omega)) dummy
  exact ⟨z,fun m x => hz (m,x)⟩

def worstAt (a : Matrix) := choose (maximumAt a)
def peak (a : Matrix) := hitsAt a (worstAt a).1 (worstAt a).2
theorem atoms (a : Matrix) (m : Msg) : Atom bundles.xs (point a m) (peak a) :=
  choose_spec (maximumAt a) m

def selected (a : Matrix) (i : Index) :=
  hitsAt a { (worstAt a).1 with idx := i } (worstAt a).2
abbrev familyBox (i : Index) := box (source i) (positive i)

theorem selectedHit (a : Matrix) (i : Index) :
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

def sMin := 2439^5
def numerator := (q + r*sMin)^256
def denominator := (q*sMin)^256

private theorem boxDraws {w : Nat} (hw : 0 < w) : (box w hw).draws = (tuples 1280 w).xs := rfl

private theorem close (i : Index) :
    total setups.xs (proximity (familyBox i)) * denominator ≤
      (offsets i).xs.length^2 * setups.xs.length * numerator := by
  let b := familyBox i
  have small : source i ≤ 8380417 := Nat.le_trans (sizes i).2.2.2 (by decide)
  have h := averageClose (pairs b.draws) setups.xs 256 sMin q r b.zeros
    (fun p a => closePair (b.image a) p) b.size
    (sourceCountAt 2439 b (sizes i).2.2.1 (boxDraws (positive i)) (maskRank small))
    (matrixCount b (matrixRank (positive i)))
  rw [pairLength] at h
  rw [← show b.draws = (offsets i).xs from boxDraws (positive i)]
  exact h

private theorem oneWidth (i : Index) :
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

theorem numeric : (2^2301 : Nat)^2 * (33*numerator) < denominator := by decide +kernel

/-- A single uniform-setup bound even if the strategy picks a profile,
    endpoints, digest and target after seeing the expanded matrix. -/
theorem averagePeak :
    total setups.xs peak * 2^2301 < setups.xs.length * bundles.xs.length := by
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

#print axioms sizes
#print axioms marginal
#print axioms averagePeak

end
end LatticePost.Wide
