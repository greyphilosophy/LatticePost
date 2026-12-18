import Sign44

/-! One interval signing attempt. The exact transport couples both the
returned signature and its oracle point, or the same generic rejection. -/

namespace LatticePost.Sign44
open PointMass
open Transform (Index)
open ClassicalGame (action)
open Classical
open scoped Lean.Grind
noncomputable section

abbrev Hint := Fin 1024 → Bool
abbrev Signature := Seeds × Vector × Hint

def flatten (x : Full) : Image :=
  fun i => x ⟨i.val/256,by omega⟩ ⟨i.val%256,by omega⟩

def t0 (t : Full) : Full :=
  fun r i => t r i - 8192*((t r i + 4095)/8192)

def adjust (t : Full) (c : Challenge) : Image :=
  flatten (fun r i => center (action (t0 t r) c.val i))

def hint (u v : Image) : Hint := fun i => decide (high (u i + v i) ≠ high (u i))

def guardLow (u : Image) : Prop :=
  ∀ i, -95154 < lowPart (u i) ∧ lowPart (u i) < 95154

def passes (u v : Image) : Prop :=
  guardLow u ∧ (∀ i, -95232 < v i ∧ v i < 95232) ∧
  ((digits 1024).xs.countP (hint u v) ≤ 80)

def after (t : Full) (c : Challenge) (u : Image) (seed : Seeds) (z : Vector) :
    Option Signature :=
  let v := adjust t c
  if passes u v ∧ (∀ i, -130993 ≤ z i ∧ z i ≤ 130993) then some (seed,z,hint u v) else none

def bindPoint (x : Input) (o : Option Signature) := o.map (fun s => (x,s))

def post (a : Matrix) (t : Full) (f : Expand) (mu : Digest) (v : Seeds) (z : Vector) :
    Option (Input × Signature) :=
  let u := flatten (residual a t z (f v))
  bindPoint (mu,encode u) (after t (f v) u v z)

/-- The guard ensures the high digits used by the simulator match those
    used by the real signer to look up the seed. -/
theorem programPoint (a : Matrix) (sk : Secrets) (y : Vector) (c : Challenge)
    (guard : guardLow (flatten (residual a sk.s2 y c))) :
    encode (image a (reduce y)) = encode (flatten (residual a sk.s2 y c)) := by
  funext i
  let r : Row := ⟨i.val/256,by omega⟩
  let j : Index := ⟨i.val%256,by omega⟩
  let e : Shift 78 := ⟨action (sk.s2 r) c.val j,actionSmall _ (sk.second r) _ _⟩
  let u := flatten (residual a sk.s2 y c) i
  have hu : u = (image a (reduce y) i - e.val) % 8380417 := rfl
  have stable := highStable u e (guard i).1 (guard i).2
  have wrap : high (image a (reduce y) i) = high (u + e.val) := by
    unfold high
    omega
  apply Fin.ext
  exact congrArg Int.toNat (wrap.trans stable)

variable {w : Nat}
def maskAt (lo : Vector) (x : Mask (w+156)) : Vector :=
  fun i => lo i - 78 + (x i).val

def draw (lo : Vector) (x : Mask (w+156)) := reduce (maskAt lo x)

def check (a : Matrix) (sk : Secrets) (f : Expand) (lo : Vector)
    (x : Mask (w+156)) (v : Seeds) : Option Signature :=
  let y := maskAt lo x
  let z := respond y sk (f v)
  if inBox w lo z then
    after (relation a sk) (f v) (flatten (residual a sk.s2 y (f v))) v z
  else none

def toSlot (x : Fin (w+156)) : Slot w 78 := ⟨x.val,by omega⟩
def fromSlot (x : Slot w 78) : Fin (w+156) := ⟨x.val.toNat,by have := x.property; omega⟩

theorem fromTo (x : Fin (w+156)) : fromSlot (toSlot (w := w) x) = x := by
  apply Fin.ext
  simp only [fromSlot,toSlot,Int.toNat_natCast]

theorem toFrom (x : Slot w 78) : toSlot (w := w) (fromSlot x) = x := by
  apply Subtype.ext
  have := x.property
  simp only [toSlot,fromSlot]
  omega

def tape (x : Mask (w+156)) (v : Seeds) : Tape Seeds 1024 w 78 :=
  (v,fun i => toSlot (x i))

theorem responseEq (sk : Secrets) (f : Expand) (lo : Vector)
    (x : Mask (w+156)) (v : Seeds) :
    response (displacement sk f) lo (tape x v) = respond (maskAt lo x) sk (f v) := by
  funext i
  simp only [response,raw,displacement,tape,respond,maskAt,toSlot]
  omega

theorem commonCheck (a : Matrix) (sk : Secrets) (f : Expand) (lo : Vector)
    (mu : Digest) (x : Mask (w+156)) (v : Seeds) :
    bindPoint (mu,encode (image a (draw lo x))) (check a sk f lo x v) =
      signer (displacement sk f) lo (post a (relation a sk) f mu) (tape x v) := by
  let y := maskAt lo x
  let z := respond y sk (f v)
  let u := flatten (residual a sk.s2 y (f v))
  unfold signer
  rw [responseEq]
  change bindPoint (mu,encode (image a (reduce y)))
    (if inBox w lo z then after (relation a sk) (f v) u v z else none) =
      if inBox w lo z then post a (relation a sk) f mu v z else none
  split
  · have eq : u = flatten (residual a (relation a sk) z (f v)) :=
      congrArg flatten (residualEq a sk y (f v))
    unfold post
    simp only [← eq]
    by_cases low : guardLow u
    · rw [programPoint a sk y (f v) low]
    · have reject : ¬ passes u (adjust (relation a sk) (f v)) := fun h => low h.1
      simp [after, reject, bindPoint]
  · rfl


def move (s : Fin 1024 → Shift 78) (x : Mask (w+156)) : Mask (w+156) :=
  fun i => fromSlot (rotate (s i) (toSlot (w := w) (x i)))

def undo (s : Fin 1024 → Shift 78) (x : Mask (w+156)) : Mask (w+156) :=
  fun i => fromSlot (unrotate (s i) (toSlot (w := w) (x i)))

theorem undoMove (s : Fin 1024 → Shift 78) (x : Mask (w+156)) :
    undo s (move s x) = x := by
  funext i
  simp only [undo,move,toFrom,leftInverse,fromTo]

theorem moveUndo (s : Fin 1024 → Shift 78) (x : Mask (w+156)) :
    move s (undo s x) = x := by
  funext i
  simp only [undo,move,toFrom,rightInverse,fromTo]

theorem profileEq (a : Matrix) (sk : Secrets) (f : Expand) (lo : Vector)
    (mu : Digest) (x : Mask (w+156)) (v : Seeds) :
    bindPoint (mu,encode (image a (draw lo x))) (check a sk f lo x v) =
      simulator lo (post a (relation a sk) f mu)
        (tape (move (displacement sk f v) x) v) := by
  rw [commonCheck,attempt]
  have e : forward (displacement sk f) (tape x v) =
      tape (move (displacement sk f v) x) v := by
    simp only [forward,tape,move,toFrom]
  rw [e]


/-- Intervals for the actual payload, including the gap at zero. -/
def lower (i : Wire.ProfileId) (msg : Seeded.Bytes (Codec44.capacity i)) : Vector :=
  let word := Codec44.digits i msg
  fun j =>
    let u := ((word j).val : Int) - Wide.halfRadix i
    u * Codec44.width i + if u ≥ 0 then 1 else 0

theorem acceptedRecovery (a : Matrix) (sk : Secrets) (f : Expand)
    (i : Wire.ProfileId) (msg : Seeded.Bytes (Codec44.capacity i))
    (x : Mask (Codec44.width i + 156)) (v : Seeds) (s : Signature)
    (h : check a sk f (lower i msg) x v = some s) :
    Codec44.recover i (Codec44.pack s.2.1) = some msg := by
  simp only [check, after] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  apply Codec44.recovery
  assumption

#print axioms profileEq
#print axioms acceptedRecovery

end
end LatticePost.Sign44
