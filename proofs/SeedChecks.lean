import SeedBudget
import SeedWords
import QuantumChecks

/-! The seeded comparison with an ideal byte-valued root. Check the
    actual sampler dimensions and exercise adaptive lookup accounting. -/
namespace LatticePost.Seeded
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

variable {q t k : Nat}

/-- The key is derived from a consistent ideal function on 32-byte seeds.
    Matrix and small-vector expansion remain ideal function roles. -/
theorem byteBound (g : Strategy b R q t k)
    (hq : q ≤ 2^125) (ht : t ≤ 2^104) (hk : k ≤ 2^60) :
    fromBytes (honest g) ≤
      fromBytes (fun _ rho mat sk => publicReader g rho mat (publicKey sk (mat rho))) +
        2 * decision g + pairSuccess g + (Nat.cast (2^133 : Nat) : R)⁻¹ := by
  rw [byteSetup,byteSetup]
  exact capped g hq ht hk

theorem noSetup (g : Strategy b R q t 0) : seeded g ≤ reference g := by
  have h := transfer g
  simp only [setupLoss,loss,Semiring.natCast_zero] at h
  grind

open Codec

theorem matrixPrefix (test : Words 341 16777216 → Words 256 8380417 → R) :
    (avg (lists 341 16777216).xs fun xs => avg (lists 256 8380417).xs fun ys =>
      test xs (matrixWord.perm (xs,ys)).2) =
    avg (lists 341 16777216).xs fun xs => avg (lists 256 8380417).xs fun ys =>
      test (matrixWord.perm (xs,ys)).1 ys := matrixWord.conditional test

theorem shortPrefix (test : Words 1000 16 → Words 256 9 → R) :
    (avg (lists 1000 16).xs fun xs => avg (lists 256 9).xs fun ys =>
      test xs (shortWord.perm (xs,ys)).2) =
    avg (lists 1000 16).xs fun xs => avg (lists 256 9).xs fun ys =>
      test (shortWord.perm (xs,ys)).1 ys := shortWord.conditional test

theorem examples :
    matrixWord.swap [8380417,8388608,8380416,0] [1,2] =
      ([8380417,8388609,2,0],[0,8380416]) ∧
    shortWord.swap [9,15,8,0,4] [1,2] = ([9,15,7,6,4],[0,8]) ∧
    shortWord.swap [15,1] [0,3] = ([15,8],[7,3]) := by decide +kernel

open Adaptive.Examples

def bitRead (addr : Fin 2 → X) (bit : V → Bool) : Read basis R X V where
  mix := walsh
  undo := involution
  address i := addr (path i)
  respond v := {
    perm := if bit v then toggle else id
    twice := by
      have h : ∀ i, toggle (toggle i) = i := by decide
      intro i; split
      · exact h i
      · rfl
    fixed := by
      have h : ∀ i, path (toggle i) = path i := by decide
      intro i; split
      · rw [h]
      · rfl }

variable (addr : Fin 2 → Seed) (later : Fin 2 → Fin 2 → ShortSeed)
  (challenge : Fin 2 → Input) (msg out : Fin 2 → Frame)

/-- A rejected first request triggers a coherent short-vector read
    whose addresses depend on the earlier measurement. -/
def exampleSearch : Tree basis R :=
  .setup (.root (bitRead addr (fun z => (z.1 0).val % 2 == 1))) <|
    .read (probe challenge true) <| .see (digits 2) path fun j =>
      .attempt (msg j) fun ans =>
        match ans with
        | some s => .submit (out j) s
        | none =>
          .setup (.short (bitRead (later j) (fun z => (z 0).val % 2 == 1))) <|
            .see (digits 2) path fun i => .attempt (msg i) fun ans' =>
              match ans' with
              | some s => .submit (out i) s
              | none => .stop

theorem exactLimits :
    Fits q t k (exampleSearch (R := R) addr later challenge msg out) ↔
      4 ≤ q ∧ 2 ≤ t ∧ 2 ≤ k := by
  simp only [exampleSearch,Fits]
  constructor
  · intro h
    have a := (h.2.2.2 0).2 none
    simp only [Fits] at a
    have z := (a.2.2 0).2 (some default)
    simp only [Fits] at z
    have := a.2.2 0
    omega
  · intro h
    refine ⟨by omega,by omega,by omega,fun j => ⟨by omega,?_⟩⟩
    intro o
    cases o with
    | some s => rw [Fits]; omega
    | none =>
      simp only [Fits]
      refine ⟨by omega,by omega,fun i => ⟨by omega,?_⟩⟩
      intro z
      cases z with
      | some s => rw [Fits]; omega
      | none => trivial

def scenario (f : Expand) (d : DigestFn) : Strategy basis R 4 2 2 where
  expand := f
  digest _ _ := d
  search _ _ _ := exampleSearch addr later challenge msg out
  initial _ _ _ := Examples.initial
  norm _ _ _ := Examples.initialNorm
  bound _ _ _ := (exactLimits addr later challenge msg out).2 (by decide)

theorem exampleTransfer (f : Expand) (d : DigestFn) :
    let g := scenario (R := R) addr later challenge msg out f d
    seeded g ≤ ordinarySuccess g + 2 * decision g + pairSuccess g +
      (Nat.cast (2^918 : Nat) : R)⁻¹ + setupLoss R 2 :=
  seededReduction _ (by decide) (by decide)

#print axioms byteBound
#print axioms noSetup
#print axioms matrixPrefix
#print axioms shortPrefix
#print axioms examples
#print axioms exactLimits
#print axioms exampleTransfer
end
end LatticePost.Seeded
