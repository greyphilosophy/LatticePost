import SeedAdaptive

/-! Sample the actual ideal tables first, then derive the public label,
    expanded matrix and small coefficients by lookup. Prove the exact
    joint law including all the outside oracles by three entry swaps. -/
namespace LatticePost.Seeded
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

theorem productMean (xs : Space X n) (ys : Space Y m) (f : X × Y → R) :
    avg (product xs ys).xs f = avg xs.xs fun x => avg ys.xs fun y => f (x,y) := by
  simp only [avg,fieldFractions,productSum,scalar,(product xs ys).size,
    xs.size,ys.size,Semiring.natCast_mul,Field.mul_inv,Semiring.mul_assoc]

theorem expose (ts : Space (X → Y) n) (ys : Space Y m) (pos : 0 < ys.xs.length)
    (i : X) (f : (X → Y) → Y → R) :
    (avg ts.xs fun h => f h (h i)) =
      avg ts.xs fun h => avg ys.xs fun y => f (put h i y) y := by
  have h := rearrange ts ys (fun t => f t.1 (t.1 i)) (swapEntry i) (swapEntry i)
    (swapTwice i) (swapTwice i)
  simp only [swapEntry,overrideEntry,put,if_true,avgConst _ pos] at h
  exact h.symm

def seeds32 := tuples 32 256
def seeds64 := tuples 64 256
def rootValues := product seeds32 (product seeds64 seeds32)
def witnesses := tuples 2816 9

theorem size32 : seeds32.xs.length = 2^256 := by rw [seeds32.size]
theorem size64 : seeds64.xs.length = 2^512 := by rw [seeds64.size]
theorem pos32 : 0 < seeds32.xs.length := by rw [size32]; decide +kernel
theorem pos64 : 0 < seeds64.xs.length := by rw [size64]; decide +kernel
theorem posRoot : 0 < rootValues.xs.length := by rw [rootValues.size]; decide +kernel

def tab {A B : Type} [Inhabited B] (xs : Space A n) (ys : Space B m) :=
  Classical.choice (Classical.choose_spec (tablesExist xs ys default)).2

theorem tabPos {A B : Type} [Inhabited B] (xs : Space A n) (ys : Space B m) :
    0 < (tab xs ys).xs.length := by
  rw [(tab xs ys).size]
  exact (Classical.choose_spec (tablesExist xs ys default)).1

def roots := tab seeds32 rootValues
def shorts := tab seeds64 witnesses
def matrices := tab seeds32 setups
def worlds := product roots shorts
def contexts := product seeds32 (product matrices worlds)
abbrev Context := Seed × PublicTable × World

theorem prodPos (xs : Space X n) (ys : Space Y m)
    (px : 0 < xs.xs.length) (py : 0 < ys.xs.length) : 0 < (product xs ys).xs.length := by
  rw [(product xs ys).size,← xs.size,← ys.size]
  exact Nat.mul_pos px py

theorem posWorld : 0 < worlds.xs.length :=
  prodPos _ _ (tabPos _ _) (tabPos _ _)

theorem posContext : 0 < contexts.xs.length :=
  prodPos _ _ pos32 (prodPos _ _ (tabPos _ _) posWorld)

abbrev Judge (R : Type) := World → Seed → PublicTable → Witness → R

def generated (test : Judge R) :=
  avg seeds32.xs fun xi => avg roots.xs fun r =>
    let key := r xi
    avg shorts.xs fun s => avg matrices.xs fun a =>
      test (r,s) key.1 a (s key.2.1)

def planted (test : Judge R) (c : Context) (sk : Witness) (a : Matrix) :=
  avg seeds64.xs fun short => avg seeds32.xs fun aux => avg seeds32.xs fun xi =>
    test (put c.2.2.1 xi (c.1,short,aux),put c.2.2.2 short sk) c.1 (put c.2.1 c.1 a) sk

/-- Coupling before any assumptions on the judge. The matrix replacement
    is retained even after removing both secret lookups. -/
theorem setupLaw (test : Judge R) :
    generated test = avg contexts.xs fun c => avg witnesses.xs fun sk =>
      avg setups.xs (planted test c sk) := by
  have e (xi : Seed) :
      (avg roots.xs fun r => avg shorts.xs fun s => avg matrices.xs fun a =>
        test (r,s) (r xi).1 a (s (r xi).2.1)) =
      avg roots.xs fun r => avg rootValues.xs fun key => avg shorts.xs fun s =>
        avg witnesses.xs fun sk => avg matrices.xs fun a => avg setups.xs fun mat =>
          test (put r xi key,put s key.2.1 sk) key.1 (put a key.1 mat) sk := by
    rw [expose roots rootValues posRoot xi (fun r key =>
      avg shorts.xs fun s => avg matrices.xs fun a => test (r,s) key.1 a (s key.2.1))]
    apply congrArg (avg roots.xs)
    funext r
    apply congrArg (avg rootValues.xs)
    funext key
    rw [expose shorts witnesses secretCount key.2.1
      (fun s sk => avg matrices.xs fun a => test (put r xi key,s) key.1 a sk)]
    apply congrArg (avg shorts.xs)
    funext s
    apply congrArg (avg witnesses.xs)
    funext sk
    exact expose matrices setups setupCount key.1
      (fun a mat => test (put r xi key,put s key.2.1 sk) key.1 a sk)
  simp only [generated,e]
  rw [avgSwap seeds32.xs roots.xs]
  simp only [avgSwap seeds32.xs rootValues.xs]
  unfold planted
  simp only [rootValues,contexts,worlds,productMean]
  simp only [avgSwap seeds32.xs shorts.xs,avgSwap seeds32.xs matrices.xs,
    avgSwap seeds32.xs witnesses.xs,avgSwap seeds32.xs setups.xs,
    avgSwap seeds64.xs shorts.xs,avgSwap seeds64.xs matrices.xs,
    avgSwap seeds64.xs witnesses.xs,avgSwap seeds64.xs setups.xs,
    avgSwap witnesses.xs matrices.xs,avgSwap shorts.xs matrices.xs,avgSwap roots.xs matrices.xs,
    avgSwap seeds32.xs roots.xs]

#print axioms expose
#print axioms size32
#print axioms size64
#print axioms setupLaw
end
end LatticePost.Seeded
