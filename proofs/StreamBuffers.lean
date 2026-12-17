import StreamBall

/-! Conservative per-draw bounds for all matrix, short and mask buffers. -/
namespace LatticePost.Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

variable {w d : Nat} (c : Codec w d)

def miss (x : Fin w) : Bool := (c.read x).isNone

theorem accounting (xs : List (Fin w)) :
    xs.countP (miss c) + (xs.filterMap c.read).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.countP_cons,List.filterMap_cons,List.length_cons]
    cases h : c.read x <;> simp [miss,h] <;> omega

def fails (k : Nat) (x : Tuple n w) : Nat :=
  if ((asList x).val.filterMap c.read).length < k then 1 else 0

theorem fails_iff (k : Nat) (x : Tuple n w) : fails c k x = 1 ↔ ¬enough c k x := by
  unfold fails enough; split <;> omega

theorem bufferBound (n k r cap bits : Nat) (hw : 0 < w) (hr : 0 < r)
    (rate : base (miss c) r ≤ cap)
    (cert : cap^n * 2^bits ≤ w^n * r^(n+1-k)) :
    avg (tuples n w).xs (fun x => (Nat.cast (fails c k x) : R)) ≤ (Nat.cast (2^bits : Nat) : R)⁻¹ := by
  apply meanCount _ _ _ (by rw [Space.size]; exact Nat.pow_pos hw)
  rw [Space.size]
  refine tailCount (miss c) r hr rate cert _ ?_ ?_
  · intro x; unfold fails; split <;> decide
  · intro x h
    have a := accounting c (List.ofFn x)
    rw [List.length_ofFn] at a
    unfold fails asList at h
    split at h
    · simp only at *; omega
    · exact False.elim (h rfl)

theorem matrixCap : base (miss matrixWord) 345 ≤ 16777216 + 16382*344 := by
  refine baseCap _ _ (by decide) (fun x => (⟨x.val/8388608*8191 + (x.val%8388608 - 8380417),
    by omega⟩ : Fin 16382)) ?_
  intro x y hx hy eq
  have same := congrArg Fin.val eq
  simp only at same
  simp only [miss,matrixWord] at hx hy
  split at hx
  · exact False.elim (Bool.false_ne_true hx)
  split at hy
  · exact False.elim (Bool.false_ne_true hy)
  exact Fin.ext (by omega)

theorem shortCap : base (miss shortWord) 4 ≤ 16 + 7*3 := by
  refine baseCap _ _ (by decide) (fun x => (⟨x.val-9,by omega⟩ : Fin 7)) ?_
  intro x y hx hy eq
  have same := congrArg Fin.val eq
  simp only at same
  simp only [miss,shortWord] at hx hy
  split at hx
  · exact False.elim (Bool.false_ne_true hx)
  split at hy
  · exact False.elim (Bool.false_ne_true hy)
  exact Fin.ext (by omega)

theorem maskCap (i : Wide.Index) :
    base (miss (maskWord i)) 294 ≤ 2^32 + 524483*293 := by
  let cut := 2^32 / Wide.source i * Wide.source i
  have bound : 2^32 < cut + 524483 := by
    have a := Nat.div_add_mod (2^32) (Wide.source i)
    rw [Nat.mul_comm] at a
    have := Nat.mod_lt (2^32) (Wide.positive i)
    have := (Wide.sizes i).2.2.2
    unfold cut
    omega
  refine baseCap _ _ (by decide) (fun x => (⟨x.val-cut,by omega⟩ : Fin 524483)) ?_
  intro x y hx hy eq
  have ge (v : Fin (2^32)) (h : miss (maskWord i) v) : cut ≤ v.val := by
    apply Nat.le_of_not_lt
    intro lt
    have a := (cutoff _ _ (Wide.positive i) v).mpr lt
    unfold miss maskWord at h
    cases e : (residueCodec (2^32) (Wide.source i) (Wide.positive i)).read v <;> simp [e] at h a
  have same := congrArg Fin.val eq
  simp only at same
  have := ge x hx
  have := ge y hy
  exact Fin.ext (by omega)

theorem maskTail (i : Wide.Index) :
    avg maskTapes.xs (fun x => (Nat.cast (fails (maskWord i) 1280 x) : R)) ≤
      (Nat.cast (2^309 : Nat) : R)⁻¹ :=
  bufferBound (maskWord i) 1325 1280 294 _ 309 (by decide) (by decide)
    (maskCap i) (by decide +kernel)

theorem matrixTail :
    avg (tuples 341 16777216).xs (fun x => (Nat.cast (fails matrixWord 256 x) : R)) ≤
      (Nat.cast (2^582 : Nat) : R)⁻¹ :=
  bufferBound matrixWord 341 256 345 _ 582 (by decide) (by decide)
    matrixCap (by decide +kernel)

theorem shortTail :
    avg (tuples 1000 16).xs (fun x => (Nat.cast (fails shortWord 256 x) : R)) ≤
      (Nat.cast (2^280 : Nat) : R)⁻¹ :=
  bufferBound shortWord 1000 256 4 _ 280 (by decide) (by decide)
    shortCap (by decide +kernel)

#print axioms accounting
#print axioms fails_iff
#print axioms bufferBound
#print axioms maskTail
#print axioms matrixTail
#print axioms shortTail
end
end LatticePost.Stream
