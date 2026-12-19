import SetupRates
import UniformBytes

/-! Draw the short-vector and matrix prefixes independently once, then
    retain the same key for any nonnegative integer-valued experiment. -/
namespace LatticePost.Reference.Setup
open PointMass Seeded Stream ClassicalGame
noncomputable section

structure BatchSpec (p n w q a b : Nat) where
  codec : Codec w q
  pad : Tuple (256*p) q
  inputs : Space (Batch p n w) a
  outputs : Space (Tuple (256*p) q) b

variable {p n w q a b u m v r c d : Nat}

def kept (s : BatchSpec p n w q a b) :=
  total s.inputs.xs (fun t => indicator (full s.codec t))

theorem partition (s : BatchSpec p n w q a b) :
    kept s + total s.inputs.xs (stops s.codec) = a := by
  have h (t : Batch p n w) : indicator (full s.codec t) + stops s.codec t = 1 := by
    by_cases e : full s.codec t <;> simp [stops,indicator,e]
  simp only [kept,← plus,h,constant,Space.size,Nat.mul_one]

theorem retained (s : BatchSpec p n w q a b) (bits : Nat)
    (tail : total s.inputs.xs (stops s.codec) * 2^bits ≤ a) :
    a*(2^bits-1) ≤ kept s * 2^bits := by
  have h := congrArg (· * 2^bits) (partition s)
  simp only [Nat.add_mul] at h
  rw [Nat.mul_sub,Nat.mul_one]
  omega

def once (s : BatchSpec p n w q a b) (f : Tuple (256*p) q → Nat) :=
  total s.inputs.xs fun t => value s.codec s.pad t f

theorem exactOnce (s : BatchSpec p n w q a b) (f : Tuple (256*p) q → Nat) :
    once s f * b = kept s * total s.outputs.xs f :=
  conditional _ _ _ _ _

def joint (s : BatchSpec p n w q a b) (t : BatchSpec u m v r c d)
    (f : Tuple (256*p) q × Tuple (256*u) r → Nat) :=
  once s fun x => once t fun y => f (x,y)

theorem exactPair (s : BatchSpec p n w q a b) (t : BatchSpec u m v r c d)
    (f : Tuple (256*p) q × Tuple (256*u) r → Nat) :
    joint s t f * (b*d) =
      kept s * kept t * total (product s.outputs t.outputs).xs f := by
  rw [joint,← Nat.mul_assoc,exactOnce,Nat.mul_assoc,PointMass.scale,prodSum]
  simp only [exactOnce,← scaleL,Nat.mul_assoc]

theorem retainedPair (s : BatchSpec p n w q a b) (t : BatchSpec u m v r c d)
    (i j : Nat) (hs : total s.inputs.xs (stops s.codec)*2^i ≤ a)
    (ht : total t.inputs.xs (stops t.codec)*2^j ≤ c) :
    (a*c)*((2^i-1)*(2^j-1)) ≤ (kept s * kept t)*(2^i*2^j) := by
  rw [Nat.mul_mul_mul_comm a,Nat.mul_mul_mul_comm (kept s)]
  exact Nat.mul_le_mul (retained s i hs) (retained t j ht)

#print axioms exactPair
#print axioms retainedPair
end
end LatticePost.Reference.Setup
