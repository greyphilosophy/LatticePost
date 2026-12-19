import SignerCount

/-! Conditional trial counts on the actual finite tape enumerator.
    A terminal class may select one output, a set of outputs, or a fatal
    return. Exhaustion is separate since it always uses the entire cap. -/
namespace LatticePost.Reference.Signer
open PointMass
variable {X α : Type}

def timed (p : Status α → Nat) (w : Nat → Nat) (f : X → Event α) (t : Nat → X) (n : Nat) :=
  w (run (f ∘ t) 0 n).used * paid p f t n

def timedScore (xs : List X) (pad : X) (p : Status α → Nat) (w : Nat → Nat)
    (f : X → Event α) (n : Nat) :=
  total (tapes xs pad n) (fun t => timed p w f t n)

def later (w : Nat → Nat) := fun k => w (k+1)

theorem firstTimed (p : Status α → Nat) (w : Nat → Nat) (f : X → Event α)
    (x : X) (t : Nat → X) (n : Nat) :
    timed p w f (cons x t) (n+1) =
      w 1 * award p (f x) + retry (f x)*timed p (later w) f t n := by
  rw [timed, first, run]
  simp only [Function.comp_apply, cons]
  cases e : f x with
  | none => simp [award, retry]
  | some v =>
    cases v with
    | some => simp [award, retry]
    | none =>
      simp only [bump, award, retry, Nat.one_mul, Nat.mul_zero, Nat.zero_add, timed, later]
      rw [shift _ 1 n]
      have eq : (fun k => (f ∘ cons x t) (1+k)) = f ∘ t := by
        funext k
        rw [Nat.add_comm]
        rfl
      rw [eq]

def stops (xs : List X) (p : Status α → Nat) (f : X → Event α) :=
  total xs (fun x => award p (f x))

def retryCount (xs : List X) (f : X → Event α) :=
  total xs (fun x => retry (f x))

theorem timedRecurrence (xs : List X) (pad : X) (p : Status α → Nat)
    (w : Nat → Nat) (f : X → Event α) (n : Nat) :
    timedScore xs pad p w f (n+1) =
      stops xs p f * (w 1 * xs.length^n) + retryCount xs f * timedScore xs pad p (later w) f n := by
  rw [timedScore, sumTapes, stops, retryCount, scale, scale, ← plus]
  apply congrArg (total xs)
  funext x
  simp only [firstTimed, plus, constant, tapeSize]
  rw [Nat.mul_comm (retry _), timedScore, scale]
  simp only [Nat.mul_comm (timed _ _ _ _ _)]
  ac_rfl

def schedule (d r : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, w => w 1 * d^n + r * schedule d r n (later w)

theorem factor (xs : List X) (pad : X) (p : Status α → Nat) (stop : p .exhausted = 0)
    (w : Nat → Nat) (f : X → Event α) (n : Nat) :
    timedScore xs pad p w f n =
      stops xs p f * schedule xs.length (retryCount xs f) n w := by
  induction n generalizing w with
  | zero => simp [timedScore, tapes, total, timed, paid, run, stop, schedule]
  | succ n ih =>
    rw [timedRecurrence, ih, schedule, Nat.mul_add (stops xs p f)]
    ac_rfl

/-- Equality after conditioning on any terminal classes of positive mass.
    Cross multiplication also covers zero counts without division. No
    assumption that the terminal probabilities coincide is needed. -/
theorem conditionalAttempts (xs : List X) (pad : X) (p q : Status α → Nat)
    (hp : p .exhausted = 0) (hq : q .exhausted = 0) (w : Nat → Nat)
    (f g : X → Event α) (same : retryCount xs f = retryCount xs g) (n : Nat) :
    timedScore xs pad p w f n * score xs pad q g n =
      timedScore xs pad q w g n * score xs pad p f n := by
  have unit (v : Status α → Nat) (rule : X → Event α) :
      score xs pad v rule n = timedScore xs pad v (fun _ => 1) rule n := by
    simp [score, timedScore, timed]
  rw [unit p, unit q, factor xs pad p hp, factor xs pad p hp,
      factor xs pad q hq, factor xs pad q hq, same]
  ac_rfl

#print axioms firstTimed
#print axioms timedRecurrence
#print axioms factor
#print axioms conditionalAttempts
end LatticePost.Reference.Signer
