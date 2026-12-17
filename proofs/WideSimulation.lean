import WideProfiles

/-!
Attempt-level classical simulation. An adaptive test may stop at any time,
see every generic rejection and make outside queries between attempts.
The bound is on the total number of trials on every branch of this tree.
-/
namespace LatticePost.Wide
open PointMass Transform ClassicalGame
open Classical
noncomputable section
set_option exponentiation.threshold 8000

abbrev Test := Play Input Seeds Msg Signature
abbrev Action := Step Input Seeds Bundle Msg Signature

def honest (a : Matrix) (sk : Secrets) (f : Expand) : Rules Input Seeds Bundle Msg Signature where
  point := point a
  check m d v := check (w := width m.idx) a sk f m.lo (d m.idx) v

def simulated (a : Matrix) (t : Full) (f : Expand) : Action :=
  fun m d v h => commit v h (simulator m.lo (post a t f m.mu)
    (tape (w := width m.idx) (d m.idx) v))

def slide (sk : Secrets) (f : Expand) (p : Bundle × Seeds) : Bundle × Seeds :=
  (fun i => move (w := width i) (displacement sk f p.2) (p.1 i),p.2)

def undoSlide (sk : Secrets) (f : Expand) (p : Bundle × Seeds) : Bundle × Seeds :=
  (fun i => undo (w := width i) (displacement sk f p.2) (p.1 i),p.2)

theorem stepEq (a : Matrix) (sk : Secrets) (f : Expand) (m : Msg)
    (p : Bundle × Seeds) (h : Oracle) :
    fresh (honest a sk f) m p.1 p.2 h =
      simulated a (relation a sk) f m (slide sk f p).1 (slide sk f p).2 h := by
  have eq (x : Input) (v : Seeds) (o : Option Signature) :
      send x v o h = commit v h (bindPoint x o) := by cases o <;> rfl
  rw [fresh, eq]
  exact congrArg (commit p.2 h)
    (profileEq (w := width m.idx) a sk f m.lo m.mu (p.1 m.idx) p.2)

/-- The fresh-seed transition, including its oracle write, can be
    simulated exactly from the unrounded public relation. -/
theorem scoreEq (a : Matrix) (sk : Secrets) (f : Expand)
    (p : Test) (t : Nat) (h : Oracle) :
    score bundles.xs seeds.xs (fresh (honest a sk f)) p t h =
    score bundles.xs seeds.xs (simulated a (relation a sk) f) p t h := by
  induction p generalizing t h with
  | stop b => rfl
  | ask x k ih => exact ih (h x) _ _
  | sign m k ih =>
    let s := simulated a (relation a sk) f
    let test := fun p : Bundle × Seeds =>
      let result := s m p.1 p.2 h
      score bundles.xs seeds.xs s (k result.1) (t-1) result.2
    have perm := reindex (product bundles seeds) (slide sk f) (undoSlide sk f)
      (fun p => by simp only [slide,undoSlide,undoMove])
      (fun p => by simp only [slide,undoSlide,moveUndo]) test
    rw [prodSum,prodSum] at perm
    refine Eq.trans ?_ perm
    rw [score]
    apply congrArg (total bundles.xs)
    funext d
    apply congrArg (total seeds.xs)
    funext v
    have e := stepEq a sk f m (d,v) h
    change fresh (honest a sk f) m d v h = _ at e
    simp only [e]
    exact ih _ _ _

def rolls (t : Nat) := ways bundles.xs seeds.xs t
def population (t : Nat) := setups.xs.length * (tableCount * rolls t)
def wins (s : Matrix → Action) (p : Matrix → Test) (t : Nat) :=
  total setups.xs fun a => total tables.xs (score bundles.xs seeds.xs (s a) (p a) t)

theorem positivePopulation (t : Nat) : 0 < population t := by
  have a : 0 < setups.xs.length := by rw [setups.size]; exact Nat.pow_pos (by decide)
  have v : 0 < seeds.xs.length := by rw [seeds.size]; exact Nat.pow_pos (by decide)
  exact Nat.mul_pos a (Nat.mul_pos tablePositive (Nat.pow_pos (Nat.mul_pos nonempty v)))

private theorem cancel {d n b l k c r : Nat} (pos : 0 < d)
    (localSum : b*d ≤ l*(k*c)) (avg : l*r < n*d) : b*r ≤ n*k*c := by
  apply Nat.le_of_mul_le_mul_right (c := d) _ pos
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ localSum)
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt avg))
  exact Nat.le_of_eq (by ac_rfl)

/-- Divide by population(t) times 2^2301. Q includes final verification.
    Each path spends at most t fresh attempts across all profiles. -/
theorem simulation (sk : Matrix → Secrets) (f : Matrix → Expand)
    (p : Matrix → Test) (q t : Nat) (fit : ∀ a, Fits (p a) q t) :
    gap (wins (fun a => real (honest a (sk a) (f a))) p t)
      (wins (fun a => simulated a (relation a (sk a)) (f a)) p t) * 2^2301 ≤
        population t * charge q t := by
  unfold population
  refine cancel nonempty ?_ averagePeak
  unfold wins
  apply Nat.le_trans (Nat.mul_le_mul_right _ (gapSum _ _ _))
  rw [scale,scale]
  apply monotone
  intro a
  have eq := funext (scoreEq a (sk a) (f a) (p a) t)
  rw [← eq]
  apply Nat.le_trans (fixedSetup tables seeds bundles.xs (honest a (sk a) (f a))
    (peak a) (atoms a) (p a) q t (fit a))
  have order (i j k l : Nat) : i*(j*(k*l)) = l*(i*j*k) := by ac_rfl
  exact Nat.le_of_eq (order tableCount (rolls t) (charge q t) (peak a))

/-- At most 2^64 requests with at most 2^40 attempts each, or any
    schedule respecting the same total, including exhausted requests. -/
theorem exampleBudget {q t : Nat} (queries : q ≤ 2^64) (tries : t ≤ 2^104) :
    charge q t * 2^2092 < 2^2301 := by
  have h : charge q t ≤ charge (2^64) (2^104) :=
    Nat.mul_le_mul tries (Nat.add_le_add (Nat.mul_le_mul_left _ queries) tries)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h) (by decide +kernel)

#print axioms scoreEq
#print axioms positivePopulation
#print axioms simulation
#print axioms exampleBudget
end
end LatticePost.Wide
