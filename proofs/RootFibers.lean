import RootDigits

/-! Rank loss at one root. The short vector must vanish or the
    response vector lies on its line. Count by deleting digits that
    can be reconstructed from this condition. -/
namespace LatticePost.Completion
open PointMass Transform
open ClassicalGame (Signed spectrum)
open Classical
open scoped Lean.Grind
noncomputable section
variable {C D b : Nat}
set_option maxHeartbeats 900000

def polyAt (loc : Fin C → Index → Fin D) (base : Fin C → Signed) (x : Tuple D b)
    (c : Fin C) : Signed := fun i => base c i + (x (loc c i)).val

def rootsAt (loc : Fin C → Index → Fin D) (base : Fin C → Signed) (x : Tuple D b) :
    Evaluations C := fun c => spectrum (polyAt loc base x c)

def vanishes (x : Evaluations C) (j : Index) : Prop := ∀ c, x c j = 0

def layout (loc : Fin C → Index → Fin D) :=
  ∀ c d i j, loc c i = loc d j → c = d ∧ i = j

def pairDigit (a : Bool) : Index := if a then 0 else 128

theorem apart (i k : Bool) (e : pairDigit i = pairDigit k) : i = k := by
  cases i <;> cases k <;> first | rfl | exact False.elim ((by decide : ¬_ ) e)

theorem asideEq {J : Type} (slot : J → Fin D) (x y : Tuple D b)
    (other : aside slot x y) (same : ∀ t, x (slot t) = y (slot t)) : x = y := by
  funext i
  by_cases included : ∃ t, slot t = i
  · obtain ⟨t,rfl⟩ := included
    exact same t
  · exact other i (fun t h => included ⟨t,h⟩)

theorem vanishMass (loc : Fin C → Index → Fin D) (inj : layout loc)
    (base : Fin C → Signed)
    (small : ∀ (x : Tuple D b) c i, -4 ≤ polyAt loc base x c i ∧ polyAt loc base x c i ≤ 4)
    (j : Index) :
    b^(2*C) * total (tuples D b).xs (fun x => bit (vanishes (rootsAt loc base x) j)) ≤ b^D := by
  let slot := fun t : Bool × Fin C => loc t.2 (pairDigit t.1)
  have unique (p q) (e : slot p = slot q) : p = q := by
    obtain ⟨col,d⟩ := inj _ _ _ _ e
    exact Prod.ext (apart _ _ d) col
  let enc := fun p : Tuple C b × Tuple C b => fun t : Bool × Fin C =>
    if t.1 then p.1 t.2 else p.2 t.2
  have same (p q) (e : enc p = enc q) : p = q :=
    Prod.ext (funext fun c => congrFun e (true,c)) (funext fun c => congrFun e (false,c))
  rw [Nat.mul_comm 2,Nat.pow_mul,Nat.pow_two]
  refine oneFiber slot unique (product (tuples C b) (tuples C b)) enc same _ ?_
  intro x y hx hy other
  apply asideEq slot x y other
  rintro ⟨flag,c⟩
  have e := shortRecovery _ _ j (small x c) (small y c)
    ((hx c).trans (hy c).symm) (by
      intro i a k
      have outside (t : Bool × Fin C) (e : slot t = loc c i) : False := by
        have hit : pairDigit t.1 = i := (inj _ _ _ _ e).2
        cases e : t.1 <;> rw [e] at hit
        · exact k hit.symm
        · exact a hit.symm
      rw [polyAt,polyAt,other _ outside])
  have eq := congrFun e (pairDigit flag)
  apply Fin.ext
  dsimp only [polyAt] at eq
  dsimp only [slot]
  omega

def otherThan (a : Fin C) (k : Fin (C-1)) : Fin C :=
  ⟨if k.val < a.val then k.val else k.val+1,by split <;> omega⟩

theorem exceptUnique (a : Fin C) (u v : Fin (C-1)) (eq : otherThan a u = otherThan a v) :
    u = v := by
  have e := congrArg Fin.val eq
  dsimp only [otherThan] at e
  apply Fin.ext
  split at e <;> split at e <;> omega

theorem exceptNe (a : Fin C) (u : Fin (C-1)) : otherThan a u ≠ a := by
  intro e
  have h := congrArg Fin.val e
  dsimp only [otherThan] at h
  split at h <;> omega

theorem lineMass (loc : Fin C → Index → Fin D) (inj : layout loc)
    (base : Fin C → Signed) (bound : b ≤ 8380417)
    (x : Evaluations C) (j : Index) (nz : ¬vanishes x j) :
    b^(C-1) * total (tuples D b).xs
      (fun y => bit (¬independentAt x (rootsAt loc base y) j)) ≤ b^D := by
  obtain ⟨a,unit⟩ := Classical.not_forall.mp nz
  let slot := fun k => loc (otherThan a k) 0
  have unique (p q) (e : slot p = slot q) : p = q := exceptUnique a _ _ (inj _ _ _ _ e).1
  refine oneFiber slot unique (tuples (C-1) b) id (fun _ _ e => e)
    (fun y => ¬independentAt x (rootsAt loc base y) j) ?_
  intro y z hy hz other
  have anchor : polyAt loc base y a = polyAt loc base z a := by
    funext i
    have outside (t) (h : slot t = loc a i) : False := exceptNe a t (inj _ _ _ _ h).1
    rw [polyAt,polyAt,other _ outside]
  have e : rootsAt loc base y a j = rootsAt loc base z a j :=
    congrArg (fun v => spectrum v j) anchor
  apply asideEq slot y z other
  intro t
  let c := otherThan a t
  have eq : rootsAt loc base y c j = rootsAt loc base z c j := by
    apply Transform.cancel unit
    have u : x a j * rootsAt loc base y c j = x c j * rootsAt loc base y a j :=
      Classical.byContradiction (fun h => hy ⟨a,c,h⟩)
    have v : x a j * rootsAt loc base z c j = x c j * rootsAt loc base z a j :=
      Classical.byContradiction (fun h => hz ⟨a,c,h⟩)
    rw [u,v,e]
  have identical := boxRecovery (polyAt loc base y c) (polyAt loc base z c) j eq (by
    intro i ne
    have outside (u) (h : slot u = loc c i) : False := ne (inj _ _ _ _ h).2.symm
    rw [polyAt,polyAt,other _ outside]) (by
    dsimp only [polyAt]; omega)
  have atZero := congrFun identical 0
  apply Fin.ext
  change (y (loc c 0)).val = (z (loc c 0)).val
  dsimp only [polyAt] at atZero
  omega

#print axioms vanishMass
#print axioms lineMass
end
end LatticePost.Completion
