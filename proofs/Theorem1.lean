import Simulator

/-!
The classical part of Theorem 1. A client chooses its next query or signing
request adaptively. Signing calls are atomic and expose only the final
signature (or failure) and the number of attempts. A test may also include
the final verification query.
-/
namespace LatticePost.ClassicalGame
open PointMass
set_option exponentiation.threshold 8000
open Classical
noncomputable section

/-- Closed classical theorem at the attempt level. No simulator equality,
    point-mass, or oracle locality hypotheses remain. -/
def claimed (diff size cost : Nat) : Prop :=
  0 < size ∧ diff ≤ size ∧ diff^2 * den ≤ (size*cost)^2 * (3*num)

def actual (sk : Matrix → Secrets) (f : Matrix → Expand) (p : Matrix → Test) (t : Nat) :=
  wins (fun a => real (honest a (sk a) (f a))) p t

def simulated (key : Matrix → Full) (f : Matrix → Expand) (p : Matrix → Test) (t : Nat) :=
  wins (fun a => simulate a (key a) (f a)) p t

def fullKey (sk : Matrix → Secrets) (a : Matrix) := relation a (sk a)

theorem attemptBound (sk : Matrix → Secrets) (f : Matrix → Expand)
    (p : Matrix → Test) (q t : Nat) (fit : ∀ a, Fits (p a) q t) :
    claimed (gap (actual sk f p t) (simulated (fullKey sk) f p t)) (population t) (charge q t) := by
  let r := fun a => honest a (sk a) (f a)
  have eq : wins (fun a => fresh (r a)) p t = simulated (fullKey sk) f p t := by
    unfold simulated wins
    apply congrArg (total setups.xs)
    funext a
    apply congrArg (total tables.xs)
    funext h
    exact scoreEq a (sk a) (f a) (p a) t h
  have bound := freshAverage r (fun _ => rfl) p q t fit
  rw [eq] at bound
  refine ⟨populationPositive t,?_,bound⟩
  exact gapBound (winsLe (fun a => real (r a)) p q t fit)
    (winsLe (fun a => simulate a (fullKey sk a) (f a)) p q t fit)

inductive Client where
  | stop (result : Bool)
  | query (x : Input) (next : Seeds → Client)
  | request (msg : Request) (next : Nat → Option Signature → Client)

def Within : Client → Nat → Nat → Prop
  | .stop _, _, _ => True
  | .query _ k, q, s => 0 < q ∧ ∀ v, Within (k v) (q-1) s
  | .request _ k, q, s => 0 < s ∧ ∀ i v, Within (k i v) q (s-1)

/-- On failure of the last trial the client sees (used, none). No client
    query is possible between two attempts of the same signing request. -/
def retriesFor (msg : Request) (k : Nat → Option Signature → Test) : Nat → Nat → Test
  | 0, used => k used none
  | n+1, used => .sign msg fun
    | none => retriesFor msg k n (used+1)
    | some o => k (used+1) (some o)

def expand (cap : Nat) : Client → Test
  | .stop b => .stop b
  | .query x k => .ask x (fun v => expand cap (k v))
  | .request msg k => retriesFor msg (fun i o => expand cap (k i o)) cap 0

private theorem fitsRetries (msg : Request) (k : Nat → Option Signature → Test)
    (q extra left used : Nat) (fits : ∀ i v t, extra ≤ t → Fits (k i v) q t) :
    Fits (retriesFor msg k left used) q (left+extra) := by
  induction left generalizing used with
  | zero => exact fits _ _ _ (by omega)
  | succ n ih =>
    rw [retriesFor,Fits]
    refine ⟨by omega, ?_⟩
    intro v
    cases v with
    | none =>
      rw [show n+1+extra-1 = n+extra by omega]
      exact ih _
    | some o => exact fits _ _ _ (by omega)

private theorem extend (p : Test) (q lo hi : Nat) (h : Fits p q lo) (le : lo ≤ hi) :
    Fits p q hi := by
  induction p generalizing q lo hi with
  | stop b => exact True.intro
  | ask x k ih =>
    rw [Fits] at h ⊢
    exact ⟨h.1,fun v => ih v _ _ _ (h.2 v) le⟩
  | sign msg k ih =>
    rw [Fits] at h ⊢
    exact ⟨by omega,fun v => ih v _ _ _ (h.2 v) (by omega)⟩

theorem fitsExpand (cap : Nat) (p : Client) (q s : Nat) (h : Within p q s) :
    Fits (expand cap p) q (cap*s) := by
  induction p generalizing q s with
  | stop b => exact True.intro
  | query x k ih =>
    rw [Within] at h
    rw [expand,Fits]
    exact ⟨h.1,fun v => ih v _ _ (h.2 v)⟩
  | request msg k ih =>
    rw [Within] at h
    cases s with
    | zero => exact False.elim (Nat.lt_irrefl 0 h.1)
    | succ s =>
      rw [expand,Nat.mul_succ,Nat.add_comm]
      apply fitsRetries
      intro i v t le
      exact extend _ _ _ _ (ih i v _ _ (h.2 i v)) le

/-- Allow all classical tapes and auxiliary functions to be fixed before the
    random oracle is sampled. The key, public challenge expansion, and binary
    test can depend on the expanded matrix. The test may even score using sk. -/
structure Environment where
  sk : Matrix → Secrets
  challenge : Matrix → Expand
  client : Matrix → Client

def tree (e : Environment) (a : Matrix) := expand 512 (e.client a)
def honestWins (s : Nat) (e : Environment) := actual e.sk e.challenge (tree e) (512*s)
def simWins (s : Nat) (e : Environment) := simulated (fullKey e.sk) e.challenge (tree e) (512*s)

theorem perEnvironment (e : Environment) (qH qS : Nat)
    (budget : ∀ a, Within (e.client a) (qH+1) qS) :
    claimed (gap (honestWins qS e) (simWins qS e)) (population (512*qS))
      (charge (qH+1) (512*qS)) :=
  attemptBound e.sk e.challenge (tree e) (qH+1) (512*qS)
    (fun a => fitsExpand 512 _ _ _ (budget a))


private theorem sumBound {A : Type} (xs : List A) (f : A → Nat) (k : Nat)
    (h : ∀ x ∈ xs, f x ≤ k) : total xs f ≤ xs.length*k := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*k)]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- Mixing over independent finite tapes, including additional setup coins,
    preserves the same probability bound. Repetitions in the list are allowed. -/
theorem mixing {A : Type} (xs : List A) (pos : 0 < xs.length)
    (f g : A → Nat) (size cost : Nat) (positive : 0 < size)
    (bound : ∀ x ∈ xs, claimed (gap (f x) (g x)) size cost) :
    claimed (gap (total xs f) (total xs g)) (xs.length * size) cost := by
  let δ := fun x => gap (f x) (g x)
  have triangle' := gapSum xs f g
  refine ⟨Nat.mul_pos pos positive, Nat.le_trans triangle' (sumBound xs δ size
    (fun x hx => (bound x hx).2.1)), ?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_right den (Nat.pow_le_pow_left triangle' 2))
  apply Nat.le_trans (Nat.mul_le_mul_right den (squareSum xs δ))
  rw [Nat.mul_assoc, scale]
  have all := sumBound xs (fun x => δ x ^ 2 * den) ((size*cost)^2*(3*num))
    (fun x hx => (bound x hx).2.2)
  apply Nat.le_trans (Nat.mul_le_mul_left xs.length all)
  apply Nat.le_of_eq
  rw [Nat.mul_assoc xs.length size cost, Nat.mul_pow xs.length, Nat.pow_two xs.length]
  ac_rfl

/-- Theorem 1, classical part. Q = qH + 1 counts the possible final
    verification. T = 512 qS bounds every retry, including exhausted calls.
    With d the gap of the two winning counts and N the total population,
    claimed states N > 0, d ≤ N, and d² den ≤ (N T (2Q+T))² (2 num).
    Thus d/N ≤ min(1, T(2Q+T)e), where e² = 2 num / den. -/
theorem classicalSimulation (worlds : List Environment) (positive : 0 < worlds.length)
    (qH qS : Nat)
    (budget : ∀ e ∈ worlds, ∀ a, Within (e.client a) (qH+1) qS) :
    claimed (gap (total worlds (honestWins qS)) (total worlds (simWins qS)))
      (worlds.length * population (512*qS)) (charge (qH+1) (512*qS)) :=
  mixing worlds positive _ _ _ _ (populationPositive _) (fun e he =>
    perEnvironment e qH qS (budget e he))

/-- The power-of-two consequence, valid also when there are no signatures. -/
theorem numericalCorollary {diff size cost : Nat} (h : claimed diff size cost) :
    diff * 2^2303 ≤ size * cost := by
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  apply Nat.le_of_mul_le_mul_right (c := 3*num) _ (by decide +kernel)
  rw [Nat.mul_pow, Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt numeric)) h.2.2

#print axioms attemptBound
#print axioms fitsExpand
#print axioms classicalSimulation
#print axioms numericalCorollary

end
end LatticePost.ClassicalGame
