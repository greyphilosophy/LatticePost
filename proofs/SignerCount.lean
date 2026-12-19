import SignerHistory
import RetryLaw

/-! Enumerate fixed-length input tapes, including unused suffixes.
    All occurrences count, even when two elements of the alphabet
    induce the same outcome. -/
namespace LatticePost.Reference.Signer
open PointMass
variable {X α : Type}

def cons (x : X) (t : Nat → X) : Nat → X
  | 0 => x
  | j+1 => t j

def tapes (xs : List X) (pad : X) : Nat → List (Nat → X)
  | 0 => [fun _ => pad]
  | n+1 => xs.flatMap fun x => (tapes xs pad n).map (cons x)

theorem sumTapes (xs : List X) (pad : X) (n : Nat) (g : (Nat → X) → Nat) :
    total (tapes xs pad (n+1)) g =
      total xs (fun x => total (tapes xs pad n) (fun t => g (cons x t))) := by
  rw [tapes]
  generalize tapes xs pad n = ts
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,sumAppend,sumMap,ih]; rfl

theorem tapeSize (xs : List X) (pad : X) (n : Nat) :
    (tapes xs pad n).length = xs.length^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := sumTapes xs pad n (fun _ => 1)
    simpa [constant,ih,Nat.pow_succ,Nat.mul_comm] using h

theorem shift (t : Nat → Event α) (j n : Nat) :
    run t j n = run (fun k => t (j+k)) 0 n := by
  suffices ∀ i, run t (j+i) n = run (fun k => t (j+k)) i n from this 0
  intro i
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [run]
    cases t (j+i) with
    | none => rfl
    | some v => cases v <;> simp [Nat.add_assoc,ih]

def paid (p : Status α → Nat) (f : X → Event α) (t : Nat → X) (n : Nat) :=
  p (run (f ∘ t) 0 n).status

def award (p : Status α → Nat) : Event α → Nat
  | none => p .error
  | some none => 0
  | some (some v) => p (.sent v)

def retry : Event α → Nat
  | some none => 1
  | _ => 0

theorem first (p : Status α → Nat) (f : X → Event α) (x : X) (t : Nat → X) (n : Nat) :
    paid p f (cons x t) (n+1) = award p (f x) + retry (f x)*paid p f t n := by
  rw [paid,run]
  simp only [Function.comp_apply,cons]
  cases e : f x with
  | none => simp [award,retry]
  | some v =>
    cases v with
    | some => simp [award,retry]
    | none =>
      simp only [bump,award,retry,Nat.one_mul,Nat.zero_add,paid]
      rw [shift _ 1 n]
      have eq : (fun k => (f ∘ cons x t) (1+k)) = f ∘ t := by
        funext k
        rw [Nat.add_comm]
        rfl
      rw [eq]

def score (xs : List X) (pad : X) (p : Status α → Nat) (f : X → Event α) (n : Nat) :=
  total (tapes xs pad n) (fun t => paid p f t n)

theorem recurrence (xs : List X) (pad : X) (p : Status α → Nat) (f : X → Event α) (n : Nat) :
    score xs pad p f (n+1) =
      total xs (fun x => award p (f x))*xs.length^n +
      total xs (fun x => retry (f x))*score xs pad p f n := by
  rw [score,sumTapes,scale,scale,← plus]
  apply congrArg (total xs)
  funext x
  simp only [first,plus,constant,tapeSize]
  rw [Nat.mul_comm _ (award _ _),Nat.mul_comm (retry _),score,scale]
  simp only [Nat.mul_comm (paid _ _ _ _)]

theorem scoreEq (xs : List X) (pad : X) (p : Status α → Nat) (f : X → Event α)
    (n : Nat) :
    let s := total xs (fun x => award p (f x))
    let r := total xs (fun x => retry (f x))
    score xs pad p f n = Completion.wins xs.length s r n + r^n * p .exhausted := by
  dsimp only
  induction n with
  | zero => simp [score,tapes,total,paid,run,Completion.wins]
  | succ n ih =>
    rw [recurrence,ih,Completion.wins,Nat.pow_succ,Nat.mul_add]
    simp only [Nat.add_assoc]
    ac_rfl

def released : Status α → Nat
  | .sent _ => 1
  | _ => 0

def failed : Status α → Nat
  | .error => 1
  | _ => 0

def empty : Status α → Nat
  | .exhausted => 1
  | _ => 0

theorem accounted (xs : List X) (pad : X) (f : X → Event α) (n : Nat) :
    score xs pad released f n + score xs pad failed f n + score xs pad empty f n =
      xs.length^n := by
  have part : ∀ e : Event α, award released e + award failed e + award empty e + retry e = 1 := by
    rintro (_|(_|v)) <;> rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [recurrence,recurrence,recurrence,Nat.pow_succ']
    have sum := congrArg (total xs) (funext (fun x => part (f x)))
    simp only [plus,constant,Nat.mul_one] at sum
    let r := total xs (fun x => retry (f x))
    have h := congrArg (fun x => r*x) ih
    dsimp only [r] at h
    rw [Nat.mul_add,Nat.mul_add] at h
    have e := congrArg (fun x => x * xs.length^n) sum
    dsimp only at e
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul] at e
    omega

#print axioms scoreEq
#print axioms accounted
#print axioms tapeSize
#print axioms first
#print axioms recurrence
end LatticePost.Reference.Signer
