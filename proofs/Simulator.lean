import Residual

/-!
The honest attempt uses y, cs₁ and cs₂. The simulator has no secret-vector
arguments. It uses the unrounded relation t, which is explicitly supplied
in the expanded-key experiment. Equality here includes the programmed input.
-/
namespace LatticePost.ClassicalGame
open PointMass Transform ClassicalStep
open Classical
noncomputable section
set_option exponentiation.threshold 8000

abbrev Hint := Fin 1536 → Bool
abbrev Signature := Seeds × Vector × Hint

def flatten (x : Full) : Image :=
  fun i => x ⟨i.val/256,by omega⟩ ⟨i.val%256,by omega⟩

def t0 (t : Full) : Full :=
  fun r i => t r i - 8192*((t r i + 4095)/8192)

def adjust (t : Full) (c : Challenge) : Image :=
  flatten (fun r i => center (action (t0 t r) c.val i))

def hint (u v : Image) : Hint := fun i => decide (high (u i + v i) ≠ high (u i))

def guardLow (u : Image) : Prop :=
  ∀ i, -261692 < lowPart (u i) ∧ lowPart (u i) < 261692

def passes (u v : Image) : Prop :=
  guardLow u ∧ (∀ i, -261888 < v i ∧ v i < 261888) ∧
  ((digits 1536).xs.countP (hint u v) ≤ 55)

def after (t : Full) (c : Challenge) (u : Image) (seed : Seeds) (z : Vector) :
    Option Signature :=
  let v := adjust t c
  if passes u v then some (seed,z,hint u v) else none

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
  let e : Shift 196 := ⟨action (sk.s2 r) c.val j,actionSmall _ (sk.second r) _ _⟩
  let u := flatten (residual a sk.s2 y c) i
  have hu : u = (image a (reduce y) i - e.val) % 8380417 := rfl
  have stable := highStable u e (guard i).1 (guard i).2
  have wrap : high (image a (reduce y) i) = high (u + e.val) := by
    unfold high
    omega
  apply Fin.ext
  exact congrArg Int.toNat (wrap.trans stable)

variable {w : Nat}
def maskAt (lo : Vector) (x : Mask (w+392)) : Vector :=
  fun i => lo i - 196 + (x i).val

def check (a : Matrix) (sk : Secrets) (f : Expand) (lo : Vector)
    (x : Mask (w+392)) (v : Seeds) : Option Signature :=
  let y := maskAt lo x
  let z := respond y sk (f v)
  if inBox w lo z then
    after (relation a sk) (f v) (flatten (residual a sk.s2 y (f v))) v z
  else none

def toSlot (x : Fin (w+392)) : Slot w 196 := ⟨x.val,by omega⟩
def fromSlot (x : Slot w 196) : Fin (w+392) := ⟨x.val.toNat,by have := x.property; omega⟩

theorem fromTo (x : Fin (w+392)) : fromSlot (toSlot (w := w) x) = x := by
  apply Fin.ext
  simp only [fromSlot,toSlot,Int.toNat_natCast]

theorem toFrom (x : Slot w 196) : toSlot (w := w) (fromSlot x) = x := by
  apply Subtype.ext
  have := x.property
  simp only [toSlot,fromSlot]
  omega

def tape (x : Mask (w+392)) (v : Seeds) : Tape Seeds 1280 w 196 :=
  (v,fun i => toSlot (x i))

theorem responseEq (sk : Secrets) (f : Expand) (lo : Vector)
    (x : Mask (w+392)) (v : Seeds) :
    response (displacement sk f) lo (tape x v) = respond (maskAt lo x) sk (f v) := by
  funext i
  simp only [response,raw,displacement,tape,respond,maskAt,toSlot]
  omega

theorem commonCheck (a : Matrix) (sk : Secrets) (f : Expand) (lo : Vector)
    (mu : Digest) (x : Mask (w+392)) (v : Seeds) :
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
      simp only [after, if_neg reject, bindPoint, Option.map_none]
  · rfl


def move (s : Fin 1280 → Shift 196) (x : Mask (w+392)) : Mask (w+392) :=
  fun i => fromSlot (rotate (s i) (toSlot (w := w) (x i)))

def undo (s : Fin 1280 → Shift 196) (x : Mask (w+392)) : Mask (w+392) :=
  fun i => fromSlot (unrotate (s i) (toSlot (w := w) (x i)))

theorem undoMove (s : Fin 1280 → Shift 196) (x : Mask (w+392)) :
    undo s (move s x) = x := by
  funext i
  simp only [undo,move,toFrom,leftInverse,fromTo]

theorem moveUndo (s : Fin 1280 → Shift 196) (x : Mask (w+392)) :
    move s (undo s x) = x := by
  funext i
  simp only [undo,move,toFrom,rightInverse,fromTo]

theorem profileEq (a : Matrix) (sk : Secrets) (f : Expand) (lo : Vector)
    (mu : Digest) (x : Mask (w+392)) (v : Seeds) :
    bindPoint (mu,encode (image a (draw lo x))) (check a sk f lo x v) =
      simulator lo (post a (relation a sk) f mu)
        (tape (move (displacement sk f v) x) v) := by
  rw [commonCheck,attempt]
  have e : forward (displacement sk f) (tape x v) =
      tape (move (displacement sk f v) x) v := by
    simp only [forward,tape,move,toFrom]
  rw [e]

def honest (a : Matrix) (sk : Secrets) (f : Expand) :
    Rules Input Seeds Draws Request Signature where
  point := input a
  check msg d v :=
    match msg.profile with
    | .bytes160 => check (w := 524091) a sk f msg.lo d.1 v
    | .bytes320 => check (w := 262045) a sk f msg.lo d.2.1 v
    | .bytes413 => check (w := 174697) a sk f msg.lo d.2.2 v

def commit (v : Seeds) (h : Oracle) : Option (Input × Signature) → Option Signature × Oracle
  | none => (none,h)
  | some (x,o) => (some o,put h x v)

/-- Algorithm of §3. The only key inputs are the expanded matrix and full t.
    A gate failure discards the pre-drawn seed and leaves the table intact. -/
def simulate (a : Matrix) (t : Full) (f : Expand) : Step Input Seeds Draws Request Signature :=
  fun msg d v h =>
    let rest := post a t f msg.mu
    commit v h (match msg.profile with
      | .bytes160 => simulator msg.lo rest (tape (w := 524091) d.1 v)
      | .bytes320 => simulator msg.lo rest (tape (w := 262045) d.2.1 v)
      | .bytes413 => simulator msg.lo rest (tape (w := 174697) d.2.2 v))

def slide (sk : Secrets) (f : Expand) (p : Draws × Seeds) : Draws × Seeds :=
  let s := displacement sk f p.2
  ((move (w := 524091) s p.1.1,move (w := 262045) s p.1.2.1,
    move (w := 174697) s p.1.2.2),p.2)

def unslide (sk : Secrets) (f : Expand) (p : Draws × Seeds) : Draws × Seeds :=
  let s := displacement sk f p.2
  ((undo (w := 524091) s p.1.1,undo (w := 262045) s p.1.2.1,
    undo (w := 174697) s p.1.2.2),p.2)

theorem unslideSlide (sk : Secrets) (f : Expand) (p : Draws × Seeds) :
    unslide sk f (slide sk f p) = p := by
  simp only [slide,unslide,undoMove]

theorem slideUnslide (sk : Secrets) (f : Expand) (p : Draws × Seeds) :
    slide sk f (unslide sk f p) = p := by
  simp only [slide,unslide,moveUndo]

private theorem commitEq (v : Seeds) (h : Oracle) (x : Input) (o : Option Signature) :
    send x v o h = commit v h (bindPoint x o) := by
  cases o <;> rfl

theorem stepEq (a : Matrix) (sk : Secrets) (f : Expand) (msg : Request)
    (p : Draws × Seeds) (h : Oracle) :
    fresh (honest a sk f) msg p.1 p.2 h =
      simulate a (relation a sk) f msg (slide sk f p).1 (slide sk f p).2 h := by
  unfold fresh
  rw [commitEq]
  simp only [honest,input,simulate,slide]
  cases msg.profile
  · exact congrArg (commit p.2 h) (profileEq (w := 524091) a sk f msg.lo msg.mu p.1.1 p.2)
  · exact congrArg (commit p.2 h) (profileEq (w := 262045) a sk f msg.lo msg.mu p.1.2.1 p.2)
  · exact congrArg (commit p.2 h) (profileEq (w := 174697) a sk f msg.lo msg.mu p.1.2.2 p.2)


abbrev Test := Play Input Seeds Request Signature

/-- Equality of the entire fresh-seed and public simulation games, for any
    initial oracle and any adaptive test. No prefix or entropy premise here. -/
theorem scoreEq (a : Matrix) (sk : Secrets) (f : Expand)
    (p : Test) (t : Nat) (h : Oracle) :
    score draws.xs seeds.xs (fresh (honest a sk f)) p t h =
    score draws.xs seeds.xs (simulate a (relation a sk) f) p t h := by
  induction p generalizing t h with
  | stop b => rfl
  | ask x k ih => exact ih (h x) _ _
  | sign msg k ih =>
    let s := simulate a (relation a sk) f
    let test := fun p : Draws × Seeds =>
      let result := s msg p.1 p.2 h
      score draws.xs seeds.xs s (k result.1) (t-1) result.2
    have perm := reindex (product draws seeds) (slide sk f) (unslide sk f)
      (unslideSlide sk f) (slideUnslide sk f) test
    rw [prodSum,prodSum] at perm
    refine Eq.trans ?_ perm
    rw [score]
    apply congrArg (total draws.xs)
    funext d
    apply congrArg (total seeds.xs)
    funext v
    have e := stepEq a sk f msg (d,v) h
    change fresh (honest a sk f) msg d v h = _ at e
    simp only [e]
    exact ih _ _ _

#print axioms programPoint
#print axioms commonCheck
#print axioms stepEq
#print axioms scoreEq

end
end LatticePost.ClassicalGame
