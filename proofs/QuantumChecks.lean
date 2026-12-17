import QuantumCertificate

/-!
A small coherent strategy on the actual challenge domain. Use a
four-coordinate Walsh transform, a controlled XOR, interference,
a measured message choice, and a retry only on rejection.
-/
namespace LatticePost.Adaptive.Examples
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform
noncomputable section
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LinearOrder R] [OrderedRing R]

abbrev basis := digits 4
def wave (u : Fin 4 → R) (i : Fin 4) : R :=
  let a := u 0
  let b := u 1
  let c := u 2
  let d := u 3
  (2:R)⁻¹ * (if i = 0 then a+b+c+d else if i = 1 then a-b+c-d
    else if i = 2 then a+b-c-d else a-b-c+d)

private theorem ip4 (v w : Fin 4 → R) :
    (coords basis).ip v w = v 0*w 0 + (v 1*w 1 + (v 2*w 2 + (v 3*w 3 + 0))) := rfl

theorem adjoint (v w : Fin 4 → R) :
    (coords basis).ip v (wave w) = (coords basis).ip (wave v) w := by
  rw [ip4,ip4]
  simp (config := { decide := true }) only [wave,if_true,if_false]
  grind

theorem involution (u : Fin 4 → R) : wave (wave u) = u := by
  have n : (2 : R) ≠ 0 := by grind
  have two := Field.inv_mul_cancel n
  have all : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  funext i
  rcases all i with h|h|h|h <;> subst i <;>
    simp (config := { decide := true }) only [wave,if_true,if_false] <;> grind

theorem unitary (u : Fin 4 → R) :
    energy (coords basis) (wave u) = energy (coords basis) u := by
  unfold energy
  rw [adjoint,involution]

def walsh : Gate (coords (R := R) basis) where
  act := wave
  back := wave
  adj := adjoint
  forward := by intro u; rw [unitary]; exact Preorder.le_refl _
  reverse := by intro u; rw [unitary]; exact Preorder.le_refl _
  preserve := unitary

def path (i : Fin 4) : Fin 2 := ⟨i.val/2,by omega⟩
def toggle (i : Fin 4) : Fin 4 := ⟨i.val ^^^ 1,by
  have h : ∀ j : Fin 4, j.val ^^^ 1 < 4 := by decide
  exact h i⟩

def probe (address : Fin 2 → Input) (enabled : Bool) : Reader basis R where
  mix := walsh
  undo := involution
  address i := address (path i)
  respond z := {
    perm := if enabled && (z 0).val % 2 == 1 then toggle else id
    twice := by
      have h : ∀ i, toggle (toggle i) = i := by decide
      intro i
      split
      · exact h i
      · rfl
    fixed := by
      have h : ∀ i, path (toggle i) = path i := by decide
      intro i
      split
      · rw [h]
      · rfl }

def strategy (addr : Fin 2 → Input) (msg : Fin 2 → Wide.Msg) (retry : Wide.Msg) :
    PlayQ basis R :=
  .read (probe addr true) <| .read (probe addr false) <|
    .see (digits 2) path fun j => .sign (msg j) fun ans =>
      match ans with
      | some _ => .stop (binary basis (fun _ => True))
      | none => .read (probe addr true) <| .sign retry fun final =>
          .stop (binary basis (fun i => final.isSome ∧ i = 1))

theorem exactLimits (addr : Fin 2 → Input) (msg : Fin 2 → Wide.Msg) (retry : Wide.Msg)
    (N t : Nat) : FitsQ N 1 t (strategy (R := R) addr msg retry) ↔ 6 ≤ N ∧ 2 ≤ t := by
  simp only [strategy,FitsQ]
  constructor
  · intro h
    have r := (h.2.2.2 0).2.2 none
    simp only [FitsQ] at r
    omega
  · intro h
    refine ⟨by omega, by omega, by omega, fun j => ⟨by omega,by omega,?_⟩⟩
    intro o
    cases o <;> simp only [FitsQ] <;> grind

def initial (i : Fin 4) : R := if i = 1 then 1 else 0

theorem initialNorm : energy (coords basis) (initial (R := R)) = 1 := by
  rw [energy,ip4]
  simp (config := { decide := true }) only [initial,if_true,if_false]
  grind

/-- Changing only the second answer bit routes probability one to
    the other classical arm. This checks that the example interferes. -/
theorem interference (addr : Fin 2 → Input) (h : Oracle)
    (first : (h (addr 0) 0).val % 2 = 0)
    (second : (h (addr 1) 0).val % 2 = 1) :
    (gate (probe addr false) h).act ((gate (probe addr true) h).act (initial (R := R))) =
      (fun i => if i = 3 then 1 else 0) := by
  have mid : (gate (probe addr true) h).act (initial (R := R)) =
      wave (fun i => if i = 3 then 1 else 0) := by
    have all : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    funext i
    rcases all i with e|e|e|e <;> subst i <;>
      simp (config := { decide := true }) [gate,probe,Gate.after,lookup,oracle,walsh,
        show path 0 = 0 from rfl,show path 1 = 0 from rfl,
        show path 2 = 1 from rfl,show path 3 = 1 from rfl,first,second,
        show toggle 2 = 3 from rfl,show toggle 3 = 2 from rfl,wave,initial] <;> grind
  rw [mid]
  exact involution _

theorem exampleTree (sk : Matrix → Secrets) (f : Matrix → Expand) (addr : Fin 2 → Input)
    (msg : Fin 2 → Wide.Msg) (retry : Wide.Msg) (s : R) (hs : 0 ≤ s) :
    let tree := fun _ : Matrix => strategy (R := R) addr msg retry
    let x := experiment (actual sk f) tree (fun _ => initial)
    let y := experiment (ideal (relationKey sk) f) tree (fun _ => initial)
    s * (x-y) ≤ allowance 5 2 s ∧ s * (y-x) ≤ allowance 5 2 s := by
  exact simulation sk f _ (fun _ => (exactLimits addr msg retry 6 2).2 (by decide))
    _ (fun _ => by rw [initialNorm]; exact Preorder.le_refl _) s hs

#print axioms unitary
#print axioms interference
#print axioms exactLimits
#print axioms exampleTree
end
end LatticePost.Adaptive.Examples
