import ProductSpread

/-! Independent uniform input digits. Each digit influences at most
    k terms. No assumption of independence between output terms. -/
namespace LatticePost.Completion.Variance
open Fork.Ideal PointMass
open scoped Lean.Grind
variable {I : Type} {N b k : Nat}
set_option maxHeartbeats 1600000

def inert (j : Fin N) (f : Table N b → Int) :=
  ∀ x v, f (replace x j v) = f x

theorem cleared (j : Fin N) (f : Table N b → Int) : inert j (avg j f) := by
  intro x v
  unfold avg row
  apply congrArg (sumZ (letters b))
  funext w
  apply congrArg f
  funext i
  by_cases h : i = j <;> simp [replace,h]

theorem preserve (j i : Fin N) (f : Table N b → Int) (h : inert j f) :
    inert j (avg i f) := by
  by_cases e : j = i
  · subst j; exact cleared _ _
  intro x v
  unfold avg row
  apply congrArg (sumZ (letters b))
  funext w
  rw [show replace (replace x j v) i w = replace (replace x i w) j v by
    funext l
    by_cases hl : l = j
    · subst l; simp [replace,e]
    · simp [replace,hl]]
  exact h _ _

theorem allFixed (f : Table N b → Int) (h : ∀ j, inert j f) (x y : Table N b) :
    f x = f y := by
  have build (js : List (Fin N)) : ∃ z, f x = f z ∧ ∀ j ∈ js, z j = y j := by
    induction js with
    | nil => exact ⟨x,rfl,by simp⟩
    | cons j js ih =>
      obtain ⟨z,same,eq⟩ := ih
      refine ⟨replace z j (y j),same.trans (h _ _ _).symm,?_⟩
      intro i mem
      by_cases e : i = j
      · simp [replace,e]
      · simp [replace,e,eq i ((List.mem_cons.mp mem).resolve_left e)]
  obtain ⟨z,same,eq⟩ := build (digits N).xs
  exact same.trans (congrArg f (funext fun j => eq j ((digits N).all j)))

theorem swapZ {X Y : Type} (xs : List X) (ys : List Y) (f : X → Y → Int) :
    sumZ xs (fun x => sumZ ys (fun y => f x y)) =
      sumZ ys (fun y => sumZ xs (fun x => f x y)) := commuteZ _ _ _

def aggregate (is : List I) (f : I → Table N b → Int) (x : Table N b) :=
  sumZ is (fun i => f i x)

theorem avgAggregate (is : List I) (f : I → Table N b → Int) (j : Fin N) :
    avg j (aggregate is f) = aggregate is (fun i => avg j (f i)) := by
  funext x
  exact swapZ (letters b) is (fun v i => f i (replace x j v))

theorem step (is : List I) (f : I → Table N b → Int) (p : I → Bool)
    (j : Fin N) (pos : 0 < b) (cost : (is.filter p).length ≤ k)
    (quiet : ∀ i, p i = false → inert j (f i))
    (ih : spread (points N b) (aggregate is (fun i => avg j (f i))) ≤
      k * sumZ is (fun i => spread (points N b) (avg j (f i)))) :
    spread (points N b) (aggregate is f) ≤
      k * sumZ is (fun i => spread (points N b) (f i)) := by
  let xs := points N b
  have part (x : Table N b) :
      spread (letters b) (row (aggregate is f) j x) ≤
      k * sumZ is (fun i => spread (letters b) (row (f i) j x)) := by
    apply sparseSpread (letters b) is (fun i => row (f i) j x) p cost
    intro i off v w
    exact (quiet i off x v).trans (quiet i off x w).symm
  have delta := leZ xs part
  rw [mulZ,swapZ xs is] at delta
  have localBound := Int.mul_le_mul_of_nonneg_left delta (Int.natCast_nonneg xs.length)
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (Int.ofNat_lt.mpr pos) (Int.ofNat_lt.mpr pos))
  rw [split j,avgAggregate,Int.mul_left_comm _ (k:Int),← mulZ is]
  simp only [split j]
  simp only [addZ,mulZ,Int.mul_add]
  rw [Int.mul_left_comm (k:Int) (↑(points N b).length)]
  exact Int.add_le_add ih localBound

theorem readK (pos : 0 < b) (is : List I) (f : I → Table N b → Int)
    (p : Fin N → I → Bool) (cost : ∀ j, (is.filter (p j)).length ≤ k)
    (quiet : ∀ j i, p j i = false → inert j (f i)) :
    spread (points N b) (aggregate is f) ≤
      k * sumZ is (fun i => spread (points N b) (f i)) := by
  suffices aux : ∀ js : List (Fin N), (∀ j, j ∉ js → ∀ i, inert j (f i)) →
      spread (points N b) (aggregate is f) ≤
        k * sumZ is (fun i => spread (points N b) (f i)) from
    aux (digits N).xs (fun j h => False.elim (h ((digits N).all j)))
  intro js
  induction js generalizing f with
  | nil =>
    intro fixed
    let z : Table N b := fun _ => ⟨0,pos⟩
    have each (i : I) : f i = fun _ => f i z :=
      funext fun x => allFixed (f i) (fun j => fixed j (by simp) i) x z
    have e : aggregate is f = fun _ => aggregate is f z := by
      funext x
      exact congrArg (sumZ is) (funext fun i => congrFun (each i) x)
    rw [e,constant]
    exact Int.mul_nonneg (Int.natCast_nonneg _) (nonneg is (fun i => positive _ (f i)))
  | cons j js ih =>
    intro fixed
    apply step is f (p j) j pos (cost j) (quiet j)
    apply ih
    · intro u i off
      exact preserve _ _ _ (quiet u i off)
    · intro u out i
      by_cases eq : u = j
      · subst u; exact cleared _ _
      · exact preserve _ _ _ (fixed _ (by simp [eq,out]) i)

#print axioms readK

#print axioms allFixed
#print axioms step
end LatticePost.Completion.Variance
