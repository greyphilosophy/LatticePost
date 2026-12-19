import CoordinateSwap

/-! Jointly uniform independent images across all rows and roots by a
    single permutation. The two selected columns may vary with the root. -/
namespace LatticePost.Completion
open Transform (F Index)
open PointMass
open scoped Lean.Grind
noncomputable section
set_option maxHeartbeats 900000
variable {C N D : Nat}
abbrev Evaluations (C : Nat) := Fin C → Index → F

def independentAt (x z : Evaluations C) (j : Index) : Prop :=
  ∃ a b, x a j * z b j ≠ x b j * z a j

def fullRank (x z : Evaluations C) : Prop := ∀ j, independentAt x z j

def terms (f : Fin C → F) : List (Fin C) → F
  | [] => 0
  | c::cs => f c + terms f cs

private theorem subtract (f g : Fin C → F) (cs : List (Fin C)) :
    terms f cs - terms g cs = terms (fun c => f c - g c) cs := by
  induction cs with
  | nil => simp only [terms]; grind -cutsat
  | cons c cs ih => simp only [terms,← ih]; grind -cutsat

private theorem away (p : Fin C) (v : F) (cs : List (Fin C)) (missing : p ∉ cs) :
    terms (fun c => if c = p then v else 0) cs = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have ne : c ≠ p := fun h => missing (List.mem_cons.mpr (Or.inl h.symm))
    rw [terms,if_neg ne,ih (fun h => missing (List.mem_cons_of_mem _ h))]
    grind -cutsat

private theorem spike (p : Fin C) (v : F) (cs : List (Fin C)) (once : cs.Nodup)
    (mem : p ∈ cs) : terms (fun c => if c = p then v else 0) cs = v := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    obtain ⟨miss,rest⟩ := List.nodup_cons.mp once
    rw [terms]
    by_cases e : c = p
    · subst c
      rw [if_pos rfl,away _ _ _ miss]
      grind -cutsat
    · rw [if_neg e,ih rest ((List.mem_cons.mp mem).resolve_left (Ne.symm e))]
      grind -cutsat

def weighted (row x : Fin C → F) := terms (fun i => row i * x i) (digits C).xs

private theorem differenceAt (a b : Fin C) (ne : a ≠ b) (r s x : Fin C → F)
    (rest : ∀ i, i ≠ a → i ≠ b → r i = s i) (eq : weighted r x = weighted s x) :
    x a * (r a - s a) + x b * (r b - s b) = 0 := by
  let A := x a * (r a - s a)
  let B := x b * (r b - s b)
  have split : (fun i => r i * x i - s i * x i) =
      (fun i => (if i = a then A else 0) - (if i = b then -B else 0)) := by
    funext i
    by_cases ha : i = a
    · subst i; rw [if_pos rfl,if_neg ne]; unfold A; grind -cutsat
    by_cases hb : i = b
    · subst i; rw [if_neg ha,if_pos rfl]; unfold B; grind -cutsat
    rw [if_neg ha,if_neg hb,rest i ha hb]
    grind -cutsat
  have h : weighted r x - weighted s x = 0 := by rw [eq]; grind -cutsat
  rw [weighted,weighted,subtract,split,← subtract,spike _ _ _ (digits C).once ((digits C).all _),
    spike _ _ _ (digits C).once ((digits C).all _)] at h
  change A+B = 0
  grind -cutsat

theorem twoPivots (a b : Fin C) (r s x z : Fin C → F) (rank : x a*z b ≠ x b*z a)
    (rest : ∀ i, i ≠ a → i ≠ b → r i = s i)
    (first : weighted r x = weighted s x) (second : weighted r z = weighted s z) :
    r = s := by
  have ne : a ≠ b := by intro h; subst b; contradiction
  have u := differenceAt a b ne r s x rest first
  have v := differenceAt a b ne r s z rest second
  have pair := pivotInjective rank 0 0 (r a,r b) (s a,s b) (by
    apply Prod.ext <;> dsimp only [pivot] <;> grind -cutsat)
  funext i
  by_cases h : i = a
  · subst i; exact congrArg Prod.fst pair
  by_cases k : i = b
  · subst i; exact congrArg Prod.snd pair
  exact rest i h k

def splitPair (x : Two N) (p : Bool × Fin N) : F :=
  if p.1 then x.1 p.2 else x.2 p.2

theorem splitUnique (x y : Two N) (eq : splitPair x = splitPair y) : x = y := by
  exact Prod.ext (funext fun i => congrFun eq (true,i)) (funext fun i => congrFun eq (false,i))

def frequency (k : Fin N) : Index := ⟨k.val%256,by omega⟩

theorem uniformImage (slot : Fin N → Fin C → Fin D)
    (inj : ∀ i j a b, slot i a = slot j b → i = j ∧ a = b)
    (cover : ∀ t, ∃ i a, slot i a = t)
    (x z : Evaluations C) (rank : fullRank x z)
    (obs : Tuple D 8380417 → Two N)
    (read : ∀ u v, obs u = obs v → ∀ k,
      let r := fun a => u (slot k a)
      let s := fun a => v (slot k a)
      let j := frequency k
      weighted r (fun a => x a j) = weighted s (fun a => x a j) ∧
      weighted r (fun a => z a j) = weighted s (fun a => z a j))
    (test : Two N → Nat) :
    (both N).xs.length * total (tuples D 8380417).xs (fun u => test (obs u)) =
      8380417^D * total (both N).xs test := by
  have pick (j : Index) : ∃ p : Fin C × Fin C, x p.1 j * z p.2 j ≠ x p.2 j * z p.1 j := by
    obtain ⟨a,b,h⟩ := rank j
    exact ⟨(a,b),h⟩
  let p (k) := Classical.choose (pick (frequency (N := N) k))
  have good (k) : x (p k).1 (frequency k)*z (p k).2 (frequency k) ≠
      x (p k).2 (frequency k)*z (p k).1 (frequency k) := Classical.choose_spec (pick _)
  let whereAt (a : Bool × Fin N) := slot a.2 (if a.1 then (p a.2).1 else (p a.2).2)
  have separated : ∀ u v, whereAt u = whereAt v → u = v := by
    rintro ⟨a,k⟩ ⟨b,i⟩ eq
    obtain ⟨same,col⟩ := inj _ _ _ _ eq
    change k = i at same
    subst i
    have ne : (p k).1 ≠ (p k).2 := by
      intro h; have g := good k; rw [h] at g; contradiction
    cases a <;> cases b <;> simp_all only [if_true,Bool.false_eq_true,if_false] <;> grind
  rw [(both N).size]
  refine jointLaw whereAt separated (both N) splitPair splitUnique obs ?_ test
  intro u v eq rest
  funext i
  obtain ⟨k,a,rfl⟩ := cover i
  obtain ⟨first,second⟩ := read u v eq k
  have same (b) (na : b ≠ (p k).1) (nb : b ≠ (p k).2) : u (slot k b) = v (slot k b) := by
    apply rest
    rintro ⟨flag,t⟩ h
    obtain ⟨e,f⟩ := inj _ _ _ _ h
    change t = k at e
    subst t
    cases flag
    · exact nb f.symm
    · exact na f.symm
  exact congrFun (twoPivots _ _ _ _ _ _ (good k) same first second) a

#print axioms twoPivots
#print axioms uniformImage
end
end LatticePost.Completion
