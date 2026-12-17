import Adaptive44

/-! Exact distribution with the actual hash lookup, for every fixed table.
The sum over seeds below is a count of consistent successes. It is not
a sampler with an independent uniformly drawn seed. -/

namespace LatticePost.Sign44
open PointMass
open ClassicalGame (reindex prodSum score real)
open Classical
noncomputable section

private theorem uniqueSeed {A : Type} [DecidableEq A] (xs : List A) (a : A) (f : A → Nat) :
    total xs (fun i => if i = a then f i else 0) = xs.count a * f a := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total,ih,List.count_cons,Nat.add_mul]
    by_cases h : x = a
    · subst x; simp [Nat.add_comm]
    · simp [h]

def paid (test : Signature → Nat) : Option Signature → Nat
  | none => 0
  | some s => test s

def consistent (h : Oracle) (test : Signature → Nat) (v : Seeds) :
    Option (Input × Signature) → Nat
  | none => 0
  | some (x,s) => if v = h x then test s else 0

def releaseCount (a : Matrix) (t : Full) (f : Expand) (m : Msg)
    (h : Oracle) (test : Signature → Nat) :=
  total bundles.xs fun d => total seeds.xs fun v =>
    consistent h test v (simulator m.lo (post a t f m.mu)
      (tape (w := width m.idx) (d m.idx) v))

def lookup (a : Matrix) (sk : Secrets) (f : Expand) (m : Msg)
    (h : Oracle) (d : Bundle) :=
  (honest a sk f).check m d (h (point a m d))

private theorem atPoint (h : Oracle) (test : Signature → Nat)
    (v : Seeds) (x : Input) (s : Option Signature) :
    consistent h test v (bindPoint x s) = if v = h x then paid test s else 0 := by
  cases s <;> simp [consistent, bindPoint, paid]

/-- The denominator on both sides is the number of bundles alone.
For each real draw the challenge table selects exactly one seed. -/
theorem fixedReleases (a : Matrix) (sk : Secrets) (f : Expand) (m : Msg)
    (h : Oracle) (test : Signature → Nat) :
    total bundles.xs (fun d => paid test (lookup a sk f m h d)) =
      releaseCount a (relation a sk) f m h test := by
  let wt := fun p : Bundle × Seeds =>
    consistent h test p.2 (simulator m.lo (post a (relation a sk) f m.mu)
      (tape (w := width m.idx) (p.1 m.idx) p.2))
  have perm := reindex (product bundles seeds) (slide sk f) (undoSlide sk f)
    (fun p => by simp only [slide,undoSlide,undoMove])
    (fun p => by simp only [slide,undoSlide,moveUndo]) wt
  rw [prodSum,prodSum] at perm
  refine Eq.trans ?_ perm
  apply congrArg (total bundles.xs)
  funext d
  have step (v : Seeds) : wt (slide sk f (d,v)) =
      if v = h (point a m d) then paid test ((honest a sk f).check m d v) else 0 := by
    simp only [wt, slide, ← profileEq, atPoint]
    rfl
  simp only [step]
  rw [uniqueSeed seeds.xs _ (fun v => paid test ((honest a sk f).check m d v)),
    seeds.once.count, if_pos (seeds.all _), Nat.one_mul]
  rfl

/-- Account for every rejection without assigning a hash input to it.
Cross addition keeps the identity in natural numbers. -/
theorem fixedLaw (a : Matrix) (sk : Secrets) (f : Expand) (m : Msg) (h : Oracle)
    (test : Option Signature → Nat) :
    total bundles.xs (fun d => test (lookup a sk f m h d)) +
      releaseCount a (relation a sk) f m h (fun _ => test none) =
    bundles.xs.length * test none +
      releaseCount a (relation a sk) f m h (fun s => test (some s)) := by
  rw [← fixedReleases, ← fixedReleases, ← constant, ← plus, ← plus]
  apply congrArg (total bundles.xs)
  funext d
  cases lookup a sk f m h d <;> simp [paid,Nat.add_comm]

private theorem liftTests {X V D M O : Type} (ds : List D) (vs : List V)
    (r s : ClassicalGame.Rules X V D M O) (h : X → V)
    (law : ∀ (m : M) (test : Option O → Nat),
      total ds (fun d => test (r.check m d (h (r.point m d)))) =
      total ds (fun d => test (s.check m d (h (s.point m d)))))
    (p : ClassicalGame.Play X V M O) (t : Nat) :
    score ds vs (real r) p t h = score ds vs (real s) p t h := by
  induction p generalizing t with
  | stop b => rfl
  | ask x k ih => exact ih (h x) _
  | sign m k ih =>
    rw [score,score]
    simp only [real, constant, ih]
    exact law m (fun out => vs.length * score ds vs (real s) (k out) (t-1) h)

/-- The complete adaptive transcript factors through the full relation.
The same table is read throughout, including on a retry after rejection. -/
theorem fixedScore (a : Matrix) (sk sk' : Secrets) (f : Expand)
    (eq : relation a sk = relation a sk') (p : Test) (t : Nat) (h : Oracle) :
    score bundles.xs seeds.xs (real (honest a sk f)) p t h =
    score bundles.xs seeds.xs (real (honest a sk' f)) p t h := by
  apply liftTests
  intro m test
  have left := fixedLaw a sk f m h test
  have right := fixedLaw a sk' f m h test
  rw [eq] at left
  exact Nat.add_right_cancel (left.trans right.symm)

#print axioms fixedReleases
#print axioms fixedLaw
#print axioms fixedScore

end
end LatticePost.Sign44
