import OneSided

/-! A centered upper estimate for the hint weight. The magnitude
    dominates the exact count of crossings for each coordinate. -/
namespace LatticePost.Completion.Variance
open PointMass Fork.Ideal
open ClassicalGame (scaleL)
open scoped Lean.Grind
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 100000
variable {N l : Nat}
abbrev Column (N : Nat) := Tuple N 8192

theorem meanMagnitude (v : Column N → Fin N → Int) {M : Nat}
    (cap : ∀ i, total (points N 8192) (fun x => (v x i).natAbs) ≤
      (points N 8192).length*M) :
    sumZ (points N 8192) (absTotal v) ≤ (8192^N : Nat)*(↑(N*M):Int) := by
  have h := combineCosts (points N 8192) (fun x i => (v x i).natAbs) 1 M
    (by intro i; rw [Nat.one_mul]; exact cap i)
  rw [Nat.one_mul,show (points N 8192).length = 8192^N from (tuples N 8192).size] at h
  unfold absTotal magnitude
  simp only [castZ]
  rw [← Int.natCast_mul]
  exact Int.ofNat_le.mpr h

variable (v : Column N → Fin N → Int) (f : Column N → Fin N → Fin l → Nat)

def upperCount := joint (absTotal v) (fun x => allNoise (f x))

def countHints (p : Column N × Tuple N l) :=
  total (letters N) (fun i => f p.1 i (p.2 i))

theorem dominates (cap : ∀ x i, hits (f x i) ≤ (v x i).natAbs)
    (p : Column N × Tuple N l) : ((l*countHints f p : Nat):Int) ≤ upperCount v f p := by
  have h := leZ (letters N) (fun i => Int.ofNat_le.mpr (cap p.1 i))
  simp only [upperCount,joint,absTotal,magnitude,allNoise,aggregate,noise,subZ,mulZ,castZ,
    countHints,Int.natCast_mul]
  rw [castZ,castZ] at h
  omega

theorem weightTail (pos : 0 < l) (h M V d b : Nat) (apart : N*M+d ≤ l*h)
    (binary : ∀ x i y, f x i y ≤ 1)
    (cap : ∀ x i, hits (f x i) ≤ (v x i).natAbs)
    (meanCap : ∀ i, total (points N 8192) (fun x => (v x i).natAbs) ≤
      (points N 8192).length*M)
    (variance : spread (points N 8192) (absTotal v) ≤
      (points N 8192).length*(points N 8192).length*(V:Int)) :
    let xs := (restricted N l).xs
    total xs (fun p => bit (h ≤ countHints f p))*((d+b)*(d+b)) ≤
      xs.length*(V+l*(N*M)+b*b) := by
  let xs := (restricted N l).xs
  have en (x) := totalEnergy pos (f x) (binary x) (fun i => magnitude (v x i))
    (fun i => Int.ofNat_le.mpr (cap x i))
  have size : (points N 8192).length = 8192^N := (tuples N 8192).size
  rw [size] at variance
  simp only [letters,points,(tuples N l).size] at en
  have joint := jointBound (tuples N 8192) (tuples N l) (absTotal v)
    (fun x => allNoise (f x)) l (N*M) V (fun x => allMean (f x)) en
    (meanMagnitude v meanCap) variance
  have pop : xs.length = 8192^N*l^N := (restricted N l).size
  have enough : 0 < xs.length := by
    rw [pop]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos pos)
  have bound := oneSided xs (upperCount v f) (N*M) (V+l*(N*M)) (l*h) d b enough apart
    (by rw [pop]; exact joint.1) (by rw [pop,Int.natCast_add,Int.natCast_mul l]; exact joint.2)
  refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) bound
  apply monotone
  intro p
  by_cases over : h ≤ countHints f p
  · have ge := Int.le_trans (Int.ofNat_le.mpr (Nat.mul_le_mul_left l over)) (dominates v f cap p)
    simp only [bit,if_pos over,if_pos ge,Nat.le_refl]
  · simp [bit,over]

#print axioms dominates
#print axioms weightTail
end LatticePost.Completion.Variance
