import MatrixPost44
import RankLoss
import Comparison44

/-! Full rank and postcheck success averaged over independent short
    secrets, uniform response digits and the expanded matrix. -/
namespace LatticePost.Completion.Mode44
open PointMass (digits tuples Tuple total bit product)
open Sign44
open Transform (Index F residue)
open ClassicalGame (spectrum Signed)
open Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 90000

abbrev Tape := Tuple 2048 5
abbrev secret := Sign44.Security.fromTape
abbrev keySet := tuples 2048 5
abbrev matrices := tuples 4096 8380417
def keyPos (c : Column) (j : Index) : Fin 2048 := ⟨256*c.val + j.val,by omega⟩
def box {w : Nat} (lo : Vector) (d : Mask w) : Vector := fun i => lo i + (d i).val

theorem keyLayout : layout keyPos := by
  intro c d i j eq
  have h := congrArg Fin.val eq
  dsimp only [keyPos] at h
  constructor <;> apply Fin.ext <;> omega

theorem maskLayout : layout maskIndex := by
  intro c d i j eq
  have h := congrArg Fin.val eq
  dsimp only [maskIndex] at h
  constructor <;> apply Fin.ext <;> omega

theorem spectra (z : Vector) (c : Column) : evaluations z c = spectrum (unpack z c) := by
  funext j
  rw [evaluations,sample,reducedPoly]
  rfl

theorem keyRoots (x : Tape) :
    evaluations (pack (secret x).s1) = rootsAt keyPos (fun _ _ => -2) x := by
  funext c
  rw [spectra,unpackPack,rootsAt]
  apply congrArg spectrum
  funext j
  change ((x (keyPos c j)).val : Int)-2 = -2 + (x (keyPos c j)).val
  omega

theorem responseRoots {w : Nat} (lo : Vector) (d : Mask w) :
    evaluations (box lo d) = rootsAt maskIndex (unpack lo) d := by
  funext c
  rw [spectra]
  rfl

def eligible {w : Nat} (lo : Vector) (p : Tape × Mask w) :=
  rank (secret p.1) (box lo p.2)

theorem enoughRank {w : Nat} (lo : Vector) (floor : 511 ≤ w) (top : w ≤ 8380417) :
    999*(product keySet (tuples 1024 w)).xs.length ≤
      1000*total (product keySet (tuples 1024 w)).xs (fun p => bit (eligible lo p)) := by
  simp only [eligible,rank,keyRoots,responseRoots]
  refine rankLoss keySet (tuples 1024 w) (rootsAt keyPos (fun _ _ => -2))
    (rootsAt maskIndex (unpack lo)) (5^(2*4)) (511^(4-1)) rank44 ?_ ?_
  · intro j
    exact vanishMass keyPos keyLayout (fun _ _ => -2) (by
      intro x c i; dsimp only [polyAt]; omega) j
  · intro j x nz
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left floor (4-1)))
      (lineMass maskIndex maskLayout (unpack lo) top _ j nz)

def survives {w : Nat} (lo : Vector) (c : Challenge) (p : Tape × Mask w) (a : Matrix) :=
  passed (secret p.1) (box lo p.2) c a

theorem boxRate {w : Nat} (lo : Vector) (floor : 511 ≤ w) (top : w ≤ 8380417)
    (c : Challenge) (nd : (c.val.map Prod.fst).Nodup) :
    286*(5^2048*w^1024)*8380417^4096 ≤
      1000*total (product keySet (tuples 1024 w)).xs (fun p =>
        total matrices.xs (fun a => bit (survives lo c p a))) := by
  refine jointPost _ matrices (eligible lo) (survives lo c) (enoughRank lo floor top)
    (by decide : 286*1000 ≤ 999*287) ?_
  intro p ok
  exact matrixPost (secret p.1) (box lo p.2) c nd ok

#print axioms keyRoots
#print axioms responseRoots
#print axioms enoughRank
#print axioms boxRate
end
end LatticePost.Completion.Mode44
