import ForgeryGame

/-!
Track the table on the uniform side of the MLWE transition. Outside
previously requested digest prefixes it is exactly the original oracle.
The invariant is maintained during every retry, including overwrites.
-/
namespace LatticePost.Forgery
open ClassicalGame PointMass Transform Bounds
open Classical
noncomputable section
set_option exponentiation.threshold 30000

open ClassicalStep

def Safe (d : DigestFn) (past : List Frame) (base h : Oracle) : Prop :=
  ∀ x : Input, (∀ m ∈ past, d m ≠ x.1) → h x = base x

theorem initial (d : DigestFn) (base : Oracle) : Safe d [] base base :=
  fun _ _ => rfl

theorem record (d : DigestFn) (past : List Frame) (base h : Oracle)
    (safe : Safe d past base h) (m : Frame) : Safe d (m::past) base h :=
  fun x outside => safe x (fun u hu => outside u (List.mem_cons_of_mem _ hu))

private theorem postOutside (a : Matrix) (t : Full) (f : Expand) (mu : Digest)
    (v : Seeds) (h : Oracle) (z : Vector) (x : Input) (diff : mu ≠ x.1) :
    (commit v h (post a t f mu v z)).2 x = h x := by
  unfold post bindPoint
  dsimp only
  cases after t (f v) (flatten (residual a t z (f v))) v z with
  | none => rfl
  | some s =>
    have ne : ∀ y : Digits, x ≠ (mu,y) := fun _ e => diff (congrArg Prod.fst e.symm)
    simp only [Option.map_some,commit,put,if_neg (ne _)]

theorem stepOutside (a : Matrix) (t : Full) (f : Expand) (msg : Request)
    (u : Draws) (v : Seeds) (h : Oracle) (x : Input) (diff : msg.mu ≠ x.1) :
    (simulate a t f msg u v h).2 x = h x := by
  unfold simulate
  dsimp only
  split <;> unfold simulator <;> split
  · exact postOutside _ _ _ _ _ _ _ _ diff
  · rfl
  · exact postOutside _ _ _ _ _ _ _ _ diff
  · rfl
  · exact postOutside _ _ _ _ _ _ _ _ diff
  · rfl

theorem stepSafe (a : Matrix) (t : Full) (f : Expand) (d : DigestFn)
    (past : List Frame) (m : Frame) (base h : Oracle)
    (safe : Safe d (m::past) base h) (u : Draws) (v : Seeds) :
    Safe d (m::past) base (simulate a t f (request d m) u v h).2 := by
  intro x outside
  exact (stepOutside a t f _ u v h x (outside m (by simp))).trans (safe x outside)

/-- On a win the public evidence passes the corresponding independent
    test. No assumption of a collision-free auxiliary function is used. -/
theorem classify (a : Matrix) (b : Relation) (f : Expand) (d : DigestFn)
    (past : List Frame) (m : Frame) (s : Signature) (base h : Oracle)
    (safe : Safe d past base h)
    (win : Win past m s (h (point a (neg b) f (d m) s))) :
    match evidence a (neg b) f d past m s with
    | .inl pair => Collision d pair
    | .inr out => Target a b f base out := by
  unfold evidence
  cases e : matching d past (d m) with
  | some old =>
    have mem := List.mem_of_find?_eq_some e
    have ok := List.find?_some e
    have eq : d old = d m := of_decide_eq_true ok
    exact ⟨fun (he : old = m) => win.1 (he ▸ mem),eq⟩
  | none =>
    have outside : ∀ old ∈ past, d old ≠ d m := by
      intro old mem eq
      exact List.find?_eq_none.mp e old mem (decide_eq_true eq)
    exact targetOfCheck a b f (d m) s base win.2.1
      (win.2.2.2.trans (safe _ outside))

def payout (v : Bool) (n : Nat) : Nat := if v then n else 0

theorem payoutSplit (a : Matrix) (b : Relation) (f : Expand) (d : DigestFn)
    (past : List Frame) (m : Frame) (s : Signature) (base h : Oracle)
    (safe : Safe d past base h) (n : Nat) :
    let v := h (point a (neg b) f (d m) s)
    payout (grade a (neg b) f d .forgery past m s v) n =
      payout (grade a (neg b) f d .collision past m s v) n +
      payout (grade a (neg b) f d (.target b base) past m s v) n := by
  dsimp only
  by_cases win : Win past m s (h (point a (neg b) f (d m) s))
  · have valid := classify a b f d past m s base h safe win
    simp only [grade,if_pos win]
    cases e : evidence a (neg b) f d past m s with
    | inl pair =>
      rw [e] at valid
      have ok : Collision d pair := valid
      simp [judge,payout,ok]
    | inr out =>
      rw [e] at valid
      have ok : Target a b f base out := valid
      simp [judge,payout,ok]
  · simp [grade,win,payout]

abbrev Attempt := Step Input Seeds Draws Request Signature

private theorem finishSplit (a : Matrix) (b : Relation) (f : Expand) (d : DigestFn)
    (past : List Frame) (out : Submission) (decoded : Option Frame) (base h : Oracle)
    (safe : Safe d past base h) (ds : List Draws) (vs : List Seeds) (step : Attempt) (n : Nat) :
    let run := fun e => score ds vs step (expand 512 (finish a (neg b) f d e past out decoded)) n h
    run .forgery = run .collision + run (.target b base) := by
  dsimp only
  cases decoded with
  | none => simp only [finish,expand,score,Bool.false_eq_true,if_false,Nat.add_zero]
  | some m =>
    simp only [finish,expand,score]
    exact payoutSplit a b f d past m out.2 base h safe (ways ds vs n)


/-- Equality, including multiplicities of all unused tapes. -/
def Partition (ds : List Draws) (vs : List Seeds) (step : Attempt) (b : Relation)
    (base : Oracle) (p : Event → Test) (n : Nat) (h : Oracle) : Prop :=
  score ds vs step (p .forgery) n h =
    score ds vs step (p .collision) n h + score ds vs step (p (.target b base)) n h

private theorem addCounts {A : Type} (xs : List A) (u v w : A → Nat)
    (h : ∀ x, u x = v x + w x) : total xs u = total xs v + total xs w := by
  rw [funext h,plus]

private theorem retrySplit (ds : List Draws) (vs : List Seeds) (step : Attempt)
    (b : Relation) (base : Oracle) (msg : Request) (inv : Oracle → Prop)
    (preserve : ∀ h, inv h → ∀ u v, inv (step msg u v h).2)
    (k : Event → Nat → Option Signature → Test)
    (ih : ∀ i o n h, inv h → Partition ds vs step b base (fun e => k e i o) n h)
    (left used n : Nat) (h : Oracle) (ok : inv h) :
    Partition ds vs step b base (fun e => retriesFor msg (k e) left used) n h := by
  induction left generalizing used n h with
  | zero => exact ih _ _ _ _ ok
  | succ j rec =>
    simp only [Partition,retriesFor,score]
    apply addCounts
    intro u
    apply addCounts
    intro v
    have next := preserve h ok u v
    cases e : step msg u v h with
    | mk o h' =>
      rw [e] at next
      cases o with
      | none => exact rec (used+1) (n-1) h' next
      | some s => exact ih (used+1) (some s) (n-1) h' next

attribute [local irreducible] decode

theorem overlaySplit (a : Matrix) (b : Relation) (f : Expand) (d : DigestFn)
    (past : List Frame) (p : Search) (base h : Oracle) (safe : Safe d past base h)
    (ds : List Draws) (vs : List Seeds) (n : Nat) :
    Partition ds vs (simulate a (Recovery.full (neg b)) f) b base
      (fun e => expand 512 (client a (neg b) f d e past p)) n h := by
  induction p generalizing past n h with
  | stop => simp only [Partition,client,expand,score,Bool.false_eq_true,if_false,Nat.add_zero]
  | submit out =>
    simp only [client]
    exact finishSplit a b f d past out (decode out.1 out.2.2.1) base h safe ds vs _ n
  | query x k ih =>
    simp only [Partition,client,expand,score]
    exact ih (h x) past h safe n
  | sign m k ih =>
    simp only [client,expand]
    apply retrySplit ds vs _ b base (request d m) (Safe d (m::past) base)
      (stepSafe a _ f d past m base) _ _ 512 0 n h (record d past base h safe m)
    intro i o t g ok
    exact ih i o (m::past) g ok t

#print axioms stepOutside
#print axioms classify
#print axioms payoutSplit
#print axioms overlaySplit

end
end LatticePost.Forgery
