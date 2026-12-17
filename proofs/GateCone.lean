import ColumnBound

/-! Deterministic two-wire circuits. Each initial wire holds one bit,
    and the designated output wires start independently of the column. -/
namespace LatticePost.ColumnInformation
open Classical PointMass ClassicalGame Transform Bounds Ordinary QuantumTarget
noncomputable section
set_option exponentiation.threshold 42000

abbrev Bits := Nat → Fin 2

structure Gate where
  i : Nat
  j : Nat
  act : Bits → Bits
  outside : ∀ s k, k ≠ i → k ≠ j → act s k = s k
  inside : ∀ s t, s i = t i → s j = t j → act s i = act t i ∧ act s j = act t j

def run : List Gate → Bits → Bits
  | [], s => s
  | g::gs, s => run gs (g.act s)

def Agree (live : Nat → Prop) (s t : Bits) := ∀ k, live k → s k = t k

private theorem step (g : Gate) (live : Nat → Prop) :
    ∃ k, ∀ s t : Bits, Agree live s t → s k = t k → Agree live (g.act s) (g.act t) := by
  have enough (s t : Bits) (same : Agree live s t)
      (both : live g.i ∨ live g.j → s g.i = t g.i ∧ s g.j = t g.j) :
      Agree live (g.act s) (g.act t) := by
    intro l hl
    by_cases i : l = g.i
    · subst l
      have h := both (.inl hl)
      exact (g.inside s t h.1 h.2).1
    by_cases j : l = g.j
    · subst l
      have h := both (.inr hl)
      exact (g.inside s t h.1 h.2).2
    rw [g.outside s l i j,g.outside t l i j,same l hl]
  by_cases i : live g.i
  · exact ⟨g.j,fun s t same e => enough s t same fun _ => ⟨same _ i,e⟩⟩
  · exact ⟨g.i,fun s t same e => enough s t same fun h => ⟨e,same _ (h.resolve_left i)⟩⟩

theorem cone (gs : List Gate) (out : Nat → Prop) :
    ∃ xs : List Nat, xs.length = gs.length ∧
      ∀ s t, Agree out s t → (∀ k ∈ xs, s k = t k) → Agree out (run gs s) (run gs t) := by
  induction gs with
  | nil => exact ⟨[],rfl,fun _ _ h _ => h⟩
  | cons g gs ih =>
    obtain ⟨xs,len,ih⟩ := ih
    obtain ⟨k,add⟩ := step g (fun l => out l ∨ l ∈ xs)
    refine ⟨k::xs,by simp [len],?_⟩
    intro s t init eq
    have h := add s t (fun l hl => hl.elim (init l) (fun e => eq l (List.mem_cons_of_mem _ e)))
      (eq k (by simp))
    exact ih _ _ (fun l e => h l (.inl e)) (fun l e => h l (.inr e))

def wins (a : Matrix) (f : Expand) (h : Oracle) (gs : List Gate)
    (init : Relation → Bits) (decode : Bits → Offer) :=
  total columns.xs fun t =>
    let o := decode (run gs (init t))
    bit (accepts a t f o (h o.vector.input))

theorem gateBound (a : Matrix) (f : Expand) (h : Oracle) (gs : List Gate)
    (init : Relation → Bits) (decode : Bits → Offer) (out : Nat → Prop)
    (fresh : ∀ t u, Agree out (init t) (init u))
    (only : ∀ s t, Agree out s t → decode s = decode t) :
    wins a f h gs init decode ≤ 2^gs.length * 49^1536 := by
  obtain ⟨xs,len,causal⟩ := cone gs out
  let code (t : Relation) := (fun i : Fin xs.length => init t (xs.get i),bins t)
  rw [← len]
  refine projection _ columns.once _ ?_ (product (tuples xs.length 2) (tuples 1536 49)) code ?_
  · intro t; dsimp only; unfold bit; split <;> omega
  · intro t u ht hu same
    have e : decode (run gs (init t)) = decode (run gs (init u)) := by
      apply only _ _ (causal _ _ (fresh _ _) ?_)
      intro l hl
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hl
      exact congrFun (congrArg Prod.fst same) i
    rw [e] at ht
    exact unique a f (decode (run gs (init u))) _ t u
      (by simpa [bit] using ht) (by simpa [bit] using hu) (congrArg Prod.snd same)

theorem gateMinimum (a : Matrix) (f : Expand) (h : Oracle) (gs : List Gate)
    (init : Relation → Bits) (decode : Bits → Offer) (out : Nat → Prop)
    (fresh : ∀ t u, Agree out (init t) (init u))
    (only : ∀ s t, Agree out s t → decode s = decode t)
    (success : 7 * columns.xs.length ≤ 32 * wins a f h gs init decode) :
    26700 ≤ gs.length := by
  apply Nat.le_of_not_lt
  intro lt
  have le : gs.length ≤ 26699 := by omega
  have cap := gateBound a f h gs init decode out fresh only
  have p : 2^gs.length ≤ 2^26699 := Nat.pow_le_pow_right (by decide) le
  exact Nat.not_lt_of_ge (Nat.le_trans success (Nat.mul_le_mul_left 32
    (Nat.le_trans cap (Nat.mul_le_mul_right _ p)))) thresholds.1

#print axioms cone
#print axioms gateBound
#print axioms gateMinimum
end
end LatticePost.ColumnInformation
