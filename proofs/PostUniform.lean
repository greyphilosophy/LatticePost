import PostBudget

/-! The postcheck success fraction, conditional on the restricted
    independent column and residual cells. All high labels and upper
    column indices can be fixed. -/
namespace LatticePost.Completion
open PointMass
open Transform (Index)
open Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 70000

variable {N m l : Nat}

def residualCell (step mid : Int) (labels : Tuple N m) (d : Tuple N l) : Fin N → Int :=
  fun i => cell step mid (labels i) (d i)

def restricted (N l : Nat) := product (tuples N 8192) (tuples N l)

theorem postUniform (step mid : Int) (hi : Int → Int) (labels : Tuple N m)
    (γ h M P pct : Nat)
    (law : ∀ (a : Fin m) (d : Fin l), hi (cell step mid a d) = a.val)
    (hints : ∀ (a : Fin m) (v : Int),
      total (digits l).xs (changes step mid hi a v) ≤ v.natAbs)
    (v : Tuple N 8192 → Fin N → Int)
    (stats : ∀ i, estimates (tuples N 8192).xs (fun x => v x i) γ M P)
    (pos : 0 < (l*10^11)*h)
    (margin : 1000*(N*(P*l*h+M*10^11)) + pct*(l*10^11)*h ≤ 1000*(l*10^11)*h)
    (passes : (Fin N → Int) → (Fin N → Int) → Prop)
    (ok : ∀ (d : Tuple N l) (z : Fin N → Int),
      (∀ i, -(γ : Int) < z i ∧ z i < γ) →
      (digits N).xs.countP (fun i => decide
        (hi (residualCell step mid labels d i + z i) ≠ hi (residualCell step mid labels d i))) < h →
      passes (residualCell step mid labels d) z) :
    pct * (restricted N l).xs.length ≤ 1000 * total (restricted N l).xs
      (fun p => bit (passes (residualCell step mid labels p.2) (v p.1))) := by
  let cost (p : Tuple N 8192 × Tuple N l) (i : Fin N) :=
    charge γ h (v p.1 i) (changes step mid hi (labels i) (v p.1 i) (p.2 i))
  apply postBudget _ cost _ h (l*10^11) _ pct pos margin
  · intro i
    exact coordinateCost (tuples N 8192) i (fun x => v x i)
      (changes step mid hi (labels i)) (hints (labels i)) (stats i) h
  · intro p small
    have joint := chargePass hi γ h (residualCell step mid labels p.2) (v p.1) (by
      simp only [residualCell,law]
      exact small)
    exact ok _ _ joint.1 joint.2

def column44 (a : Tuple 1024 1023) (x : Tuple 1024 8192) : Sign44.Full :=
  fun r j => (column (a (Sign44.output r j)) (x (Sign44.output r j))).val

def column65 (a : Tuple 1536 1023) (x : Tuple 1536 8192) : ClassicalGame.Full :=
  fun r j => (column (a (Transform.output r j)) (x (Transform.output r j))).val

theorem low44 (a : Tuple 1024 1023) (x : Tuple 1024 8192) (r : Sign44.Row) :
    Sign44.t0 (column44 a x) r = lowPoly (Sign44.output r) x := by
  funext j
  exact lowDigit _ _

theorem low65 (a : Tuple 1536 1023) (x : Tuple 1536 8192) (r : Transform.Row) :
    ClassicalGame.t0 (column65 a x) r = lowPoly (Transform.output r) x := by
  funext j
  exact lowDigit _ _

theorem stats44 (a : Tuple 1024 1023) (c : Sign44.Challenge)
    (nd : (c.val.map Prod.fst).Nodup) (i : Fin 1024) :
    estimates (tuples 1024 8192).xs (fun x => Sign44.adjust (column44 a x) c i)
      95232 11799 1 := by
  let r : Sign44.Row := ⟨i.val/256,by omega⟩
  let j : Index := ⟨i.val%256,by omega⟩
  simp only [Sign44.adjust,Sign44.flatten,low44]
  exact adjust44 (Sign44.output r) (by
    intro k t eq
    have h := congrArg Fin.val eq
    dsimp only [Sign44.output] at h
    apply Fin.ext; omega) j c.val nd c.property

theorem stats65 (a : Tuple 1536 1023) (c : ClassicalGame.Challenge)
    (nd : (c.val.map Prod.fst).Nodup) (i : Fin 1536) :
    estimates (tuples 1536 8192).xs (fun x => ClassicalGame.adjust (column65 a x) c i)
      261888 13222 0 := by
  let r : Transform.Row := ⟨i.val/256,by omega⟩
  let j : Index := ⟨i.val%256,by omega⟩
  simp only [ClassicalGame.adjust,ClassicalGame.flatten,low65]
  exact adjust65 (Transform.output r) (by
    intro k t eq
    have h := congrArg Fin.val eq
    dsimp only [Transform.output] at h
    apply Fin.ext; omega) j c.val nd c.property

theorem post44 (a : Tuple 1024 1023) (labels : Tuple 1024 44) (c : Sign44.Challenge)
    (nd : (c.val.map Prod.fst).Nodup) :
    216 * (restricted 1024 190307).xs.length ≤
    1000 * total (restricted 1024 190307).xs (fun p =>
      bit (Sign44.passes (residualCell 190464 95153 labels p.2) (Sign44.adjust (column44 a p.1) c))) := by
  refine postUniform 190464 95153 Sign44.high labels 95232 81 11799 1 216
    (fun h d => (cell44 h d).1) hints44 (fun x => Sign44.adjust (column44 a x) c)
    (stats44 a c nd) (by decide) (by decide) Sign44.passes ?_
  intro d z small hint
  refine ⟨?_,small,Nat.le_of_lt_succ hint⟩
  intro i
  rw [residualCell,(cell44 (labels i) (d i)).2]
  omega

theorem post65 (a : Tuple 1536 1023) (labels : Tuple 1536 16) (c : ClassicalGame.Challenge)
    (nd : (c.val.map Prod.fst).Nodup) :
    307 * (restricted 1536 523383).xs.length ≤
    1000 * total (restricted 1536 523383).xs (fun p =>
      bit (ClassicalGame.passes (residualCell 523776 261691 labels p.2)
        (ClassicalGame.adjust (column65 a p.1) c))) := by
  refine postUniform 523776 261691 high labels 261888 56 13222 0 307
    (fun h d => (cell65 h d).1) hints65 (fun x => ClassicalGame.adjust (column65 a x) c)
    (stats65 a c nd) (by decide) (by decide) ClassicalGame.passes ?_
  intro d z small hint
  refine ⟨?_,small,Nat.le_of_lt_succ hint⟩
  intro i
  rw [residualCell,(cell65 (labels i) (d i)).2]
  omega

#print axioms postUniform
#print axioms stats44
#print axioms stats65
#print axioms post44
#print axioms post65
end
end LatticePost.Completion
