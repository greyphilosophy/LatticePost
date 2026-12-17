import SeedSetup

/-! A 128-byte ideal root output and a triple of independent fields
    describe the same random function, including subsequent reads. -/
namespace LatticePost.Seeded
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

abbrev Bytes (n : Nat) := Tuple n 256

def joinBytes (x : Bytes n) (y : Bytes m) : Bytes (n+m) :=
  Fin.addCases (motive := fun _ => Fin 256) x y

def separate (z : Bytes (n+m)) : Bytes n × Bytes m :=
  (fun i => z (Fin.castAdd m i),fun i => z (Fin.natAdd n i))

theorem joinSplit (z : Bytes (n+m)) :
    joinBytes (separate z).1 (separate z).2 = z := by
  funext i
  cases i using Fin.addCases <;>
    simp only [joinBytes,separate,Fin.addCases_left,Fin.addCases_right]

theorem splitJoin (x : Bytes n) (y : Bytes m) :
    separate (joinBytes x y) = (x,y) := by
  simp only [separate,joinBytes,Fin.addCases_left,Fin.addCases_right]

def parse (z : Bytes 128) : RootValue :=
  let a := separate (n := 32) (m := 96) z
  (a.1,separate (n := 64) (m := 32) a.2)

def encode (p : RootValue) : Bytes 128 :=
  joinBytes p.1 (joinBytes p.2.1 p.2.2)

theorem decode (p : RootValue) : parse (encode p) = p := by
  simp only [parse,encode,splitJoin]

theorem restore (z : Bytes 128) : encode (parse z) = z := by
  simp only [parse,encode,joinSplit]

theorem lawOfBijection (xs : Space X n) (ys : Space Y m)
    (nx : 0 < xs.xs.length) (ny : 0 < ys.xs.length)
    (f : X → Y) (g : Y → X) (left : ∀ x, g (f x) = x)
    (right : ∀ y, f (g y) = y) (test : Y → R) :
    (avg xs.xs fun x => test (f x)) = avg ys.xs test := by
  let flip := fun t : X × Y => (g t.2,f t.1)
  have twice : ∀ t, flip (flip t) = t := by intro t; simp only [flip,left,right]
  have e := rearrange xs ys (fun t => test t.2) flip flip twice twice
  simp only [flip,avgConst _ nx,avgConst _ ny] at e
  exact e

def rawRoots := tab seeds32 (tuples 128 256)

theorem rootBytes (test : Roots → R) :
    (avg rawRoots.xs fun raw => test (fun xi => parse (raw xi))) = avg roots.xs test := by
  exact lawOfBijection rawRoots roots (tabPos _ _) (tabPos _ _)
    (fun h i => parse (h i)) (fun h i => encode (h i))
    (by intro h; funext i; exact restore _) (by intro h; funext i; exact decode _) test

def fromBytes (test : Judge R) :=
  avg seeds32.xs fun xi => avg rawRoots.xs fun raw =>
    let key := parse (raw xi)
    avg shorts.xs fun s => avg matrices.xs fun a =>
      test ((fun i => parse (raw i)),s) key.1 a (s key.2.1)

theorem byteSetup (test : Judge R) : fromBytes test = generated test := by
  apply congrArg (avg seeds32.xs)
  funext xi
  exact rootBytes (fun r => avg shorts.xs fun s => avg matrices.xs fun a =>
    test (r,s) (r xi).1 a (s (r xi).2.1))

#print axioms decode
#print axioms restore
#print axioms rootBytes
#print axioms byteSetup
end
end LatticePost.Seeded
