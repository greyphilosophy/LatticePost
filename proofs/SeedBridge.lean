import Classical

/-! A separate classical interface for the direct self-target route.
    A client can read the seed oracle and independently expand any seed.
    It has no other access to the sampled tables. Both query budgets include
    internal calls, and a final read must precede a successful output. -/
namespace LatticePost.Bridge
open PointMass ClassicalGame Classical
noncomputable section

variable {X S Y : Type} {q f m d : Nat}

/-- X is a target input, S a seed, and Y the challenge polynomial.
    A client can fail or submit an input and a proposed challenge.
    Other checks on the proposed answer can be performed before submission. -/
inductive Client (X S Y : Type) : Nat → Nat → Type where
  | stop {q f} (out : Option (X × Y)) : Client X S Y q f
  | read {q f} (x : X) (next : S → Client X S Y q f) : Client X S Y (q+1) f
  | expand {q f} (s : S) (next : Y → Client X S Y q f) : Client X S Y q (f+1)

structure Cache (X S Y : Type) where
  recorded : X → Option (S × Y)
  image : S → Option Y

def empty : Cache X S Y := ⟨fun _ => none,fun _ => none⟩

def put (m₀ : Cache X S Y) (s : S) (y : Y) : Cache X S Y :=
  { m₀ with image := fun t => if t = s then some ((m₀.image s).getD y) else m₀.image t }

/-- A repeated input returns its old seed. On a fresh input remember
    the expansion along with the seed, even before the client asks for it. -/
def lookup (a : Cache X S Y) (x : X) (s : S) (y : Y) : S × Cache X S Y :=
  match a.recorded x with
  | some v => (v.1,a)
  | none =>
    (s,{ put a s y with recorded := fun z =>
      if z = x then some (s,(a.image s).getD y) else a.recorded z })

def hit (a : Cache X S Y) (x : X) (s : S) : Bool :=
  (a.recorded x).isNone && (a.image s).isSome

/-- The polynomial stored at each queried input agrees with the public
    expansion table at its seed. Thus the cached final test is valid. -/
def consistent (a : Cache X S Y) : Prop :=
  ∀ x s y, a.recorded x = some (s,y) → a.image s = some y

theorem initial : consistent (empty : Cache X S Y) := by
  intro x s y h
  contradiction

theorem afterExpand {a : Cache X S Y} (h : consistent a) (s : S) (y : Y) :
    consistent (put a s y) := by
  intro x t z ht
  have v := h x t z ht
  by_cases eq : t = s
  · subst t; simp [put,v]
  · simp [put,eq,v]

theorem afterRead {a : Cache X S Y} (h : consistent a) (x : X) (s : S) (y : Y) :
    consistent (lookup a x s y).2 := by
  unfold lookup
  split
  · exact h
  · intro z t u ht
    by_cases eq : z = x
    · subst z
      simp at ht
      obtain ⟨rfl,rfl⟩ := ht
      simp [put]
    · simp only [if_neg eq] at ht
      exact afterExpand h s y z t u ht

/-- At an unassigned input on a non-aborting path, the stored value
    is exactly the independent oracle reply y. -/
theorem freshReply (a : Cache X S Y) (x : X) (s : S) (y : Y)
    (fresh : a.recorded x = none) (ok : hit a x s = false) :
    (lookup a x s y).2.recorded x = some (s,y) := by
  cases e : a.image s with
  | none => simp [lookup,fresh,e]
  | some u => simp [hit,fresh,e] at ok

#print axioms initial
#print axioms afterExpand
#print axioms afterRead
#print axioms freshReply

def accepted (a : Cache X S Y) : Option (X × Y) → Prop
  | none => False
  | some (x,y) => (a.recorded x).map Prod.snd = some y

/-- Pad repeats and unused slots with independent dummy draws. -/
def volume (m d q f : Nat) := (m*d)^q * d^f

variable (ss : Space S m) (ys : Space Y d)

/-- With cut=false this lazily samples H and F. With cut=true, the
    fresh y at a first x is the polynomial oracle reply at x. Abort
    if that reply would have to replace a previously assigned image. -/
def wins (cut : Bool) {q f : Nat} (p : Client X S Y q f) (a : Cache X S Y) : Nat :=
  match p with
  | .stop out => if accepted a out then volume m d q f else 0
  | .read x next => total ss.xs fun s => total ys.xs fun y =>
      if cut && hit a x s then 0 else
      wins cut (next (lookup a x s y).1) (lookup a x s y).2
  | .expand s next => total ys.xs fun y =>
      wins cut (next ((a.image s).getD y)) (put a s y)

def used (a : Cache X S Y) := total ss.xs fun s => bit ((a.image s).isSome = true)

private theorem putBound (a : Cache X S Y) (s : S) (y : Y) :
    used ss (put a s y) ≤ used ss a + 1 := by
  let eq := fun t => bit (t = s)
  have b : total ss.xs eq ≤ 1 := by
    apply atMostOne _ ss.once
    · intro t; unfold eq bit; split <;> decide
    · intro t u ht hu
      simp [eq,bit] at ht hu
      exact ht.trans hu.symm
  refine Nat.le_trans ?_ (Nat.add_le_add_left b _)
  unfold used
  rw [← plus]
  apply monotone
  intro t
  by_cases h : t = s <;> simp [put,h,eq,bit]

private theorem lookupBound (a : Cache X S Y) (x : X) (s : S) (y : Y) :
    used ss (lookup a x s y).2 ≤ used ss a + 1 := by
  unfold lookup
  split
  · exact Nat.le_succ _
  · exact putBound ss a s y

private theorem readVol :
    volume m d (q+1) f = m*(d*volume m d q f) := by
  unfold volume
  rw [Nat.pow_succ]
  ac_rfl

private theorem expandVol :
    volume m d q (f+1) = d*volume m d q f := by
  unfold volume
  rw [Nat.pow_succ]
  ac_rfl

theorem winsBound (cut : Bool) (p : Client X S Y q f) (a : Cache X S Y) :
    wins ss ys cut p a ≤ volume m d q f := by
  induction p generalizing a with
  | stop => rw [wins]; split <;> omega
  | @read q f x next ih =>
    rw [wins,readVol]
    refine Nat.le_trans (boundSum _ _ (d*volume m d q f) ?_) (by rw [ss.size]; exact Nat.le_refl _)
    intro s
    refine Nat.le_trans (boundSum _ _ (volume m d q f) ?_) (by rw [ys.size]; exact Nat.le_refl _)
    intro y
    split
    · exact Nat.zero_le _
    · exact ih _ _
  | expand s next ih =>
    rw [wins,expandVol]
    simpa only [ys.size,constant] using
      (monotone ys.xs (fun y => ih ((a.image s).getD y) (put a s y)))

/-- Charge the seeds already assigned before the next first visit. -/
def loss : Nat → Nat → Nat
  | 0, _ => 0
  | q+1, n => loss q (n+1) + n

theorem twiceLoss (q n : Nat) : 2*loss q n = q*(2*n+(q-1)) := by
  induction q generalizing n with
  | zero => simp [loss]
  | succ q ih =>
    rw [loss,Nat.mul_add,ih,Nat.add_sub_cancel]
    cases q with
    | zero => simp
    | succ q =>
      rw [Nat.add_sub_cancel]
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
      omega

private theorem sumRead (v r n : Nat) (a : Cache X S Y)
    (left right : S → Y → Nat) (bound : used ss a ≤ n)
    (each : ∀ s y, left s y*m ≤ right s y*m + v*r +
      bit ((a.image s).isSome = true)*(v*m)) :
    total ss.xs (fun s => total ys.xs (left s))*m ≤
    total ss.xs (fun s => total ys.xs (right s))*m + m*(d*v)*(r+n) := by
  have h := monotone ss.xs (fun s => monotone ys.xs (each s))
  simp only [plus,constant,ss.size,ys.size,← scale] at h
  rw [Nat.mul_add,← Nat.add_assoc]
  apply Nat.le_trans h
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    exact Nat.le_of_eq (by ac_rfl)
  · rw [← scaleL,← scale]
    calc
      _ = used ss a * (m*(d*v)) := by unfold used; ac_rfl
      _ ≤ n * (m*(d*v)) := Nat.mul_le_mul_right _ bound
      _ = _ := Nat.mul_comm _ _

private theorem comparison (p : Client X S Y q f) (a : Cache X S Y)
    (n : Nat) (bound : used ss a ≤ n) :
    wins ss ys false p a*m ≤ wins ss ys true p a*m + volume m d q f * loss q (n+f) := by
  induction p generalizing a n with
  | stop => rw [wins,wins]; exact Nat.le_add_right _ _
  | @expand q f s next ih =>
    have b (y : Y) := ih ((a.image s).getD y) (put a s y) (n+1)
      (Nat.le_trans (putBound ss a s y) (Nat.add_le_add_right bound 1))
    have h := monotone ys.xs b
    rw [wins,wins,expandVol]
    rw [plus,constant,ys.size,← scale,← scale] at h
    rw [Nat.mul_assoc d,show n+(f+1) = n+1+f by omega]
    exact h
  | @read q f x next ih =>
    rw [wins,wins,readVol,loss]
    apply sumRead ss ys _ _ _ a _ _ (Nat.le_trans bound (Nat.le_add_right _ _))
    intro s y
    simp only [Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false]
    split
    · next bad =>
        have b : (a.image s).isSome = true := (Bool.and_eq_true _ _ |>.mp bad).2
        rw [bit,if_pos b,Nat.one_mul]
        exact Nat.le_trans (Nat.mul_le_mul_right m (winsBound ss ys _ _ _))
          (Nat.le_add_left _ _)
    · have h := ih (lookup a x s y).1 (lookup a x s y).2 (n+1)
        (Nat.le_trans (lookupBound ss a x s y) (Nat.add_le_add_right bound 1))
      rw [show n+1+f = n+f+1 by omega] at h
      exact Nat.le_trans h (Nat.le_add_right _ _)

/-- Dividing by volume*m gives the additive charge
    (q*f + q*(q-1)/2)/m. The client may adapt all its queries. -/
theorem seedToPolynomial (p : Client X S Y q f) :
    wins ss ys false p empty*m ≤
      wins ss ys true p empty*m + volume m d q f * loss q f := by
  simpa only [Nat.zero_add] using
    comparison ss ys p empty 0 (by simp [used,empty,bit,constant])

#print axioms winsBound
#print axioms twiceLoss
#print axioms seedToPolynomial

end
end LatticePost.Bridge
