import SignerCount

/-! A continuation starts at the first unspent position, even when
    a job succeeds early. Prefixes are indexed from zero. -/
namespace LatticePost.Reference.Signer.Sequence
open PointMass
variable {X α : Type}

def drop (t : Nat → X) (j : Nat) := fun i => t (j+i)

def combine (pay : Status α → Nat) (f : X → Event α) (k : Nat)
    (g : (Nat → X) → Nat) (t : Nat → X) :=
  let r := run (f ∘ t) 0 k
  pay r.status * g (drop t r.used)

theorem head (pay : Status α → Nat) (f : X → Event α) (k : Nat)
    (g : (Nat → X) → Nat) (x : X) (t : Nat → X) :
    combine pay f (k+1) g (cons x t) =
      award pay (f x) * g t + retry (f x) * combine pay f k g t := by
  have rest : ∀ n, drop (cons x t) (n+1) = drop t n := by
    intro n
    funext i
    simp only [drop,Nat.succ_add,cons]
  have e : run (f ∘ cons x t) 1 k = run (f ∘ t) 0 k := by
    rw [shift _ 1]
    have eq : (fun i => (f ∘ cons x t) (1+i)) = f ∘ t := by
      funext i
      rw [Nat.add_comm]
      rfl
    rw [eq]
  have base : drop (cons x t) 1 = t := by
    rw [rest 0]
    funext i; simp [drop]
  rw [combine,run]
  simp only [Function.comp_apply,cons]
  cases h : f x with
  | none => simp [award,retry,base]
  | some v =>
    cases v with
    | some => simp [award,retry,base]
    | none => simp only [award,retry,bump,rest,e,Nat.zero_mul,Nat.one_mul,Nat.zero_add,combine]

def stable (xs : List X) (pad : X) (g : (Nat → X) → Nat) (l s : Nat) :=
  ∀ extra, total (tapes xs pad (l+extra)) g = xs.length^extra * s

theorem extend (xs : List X) (pad : X) (pay : Status α → Nat) (f : X → Event α)
    (g : (Nat → X) → Nat) (l s k : Nat) (h : stable xs pad g l s) :
    stable xs pad (combine pay f k g) (k+l) (score xs pad pay f k * s) := by
  induction k with
  | zero =>
    intro extra
    have zero : combine pay f 0 g = fun t => pay .exhausted * g t := by
      funext t
      have e : drop t 0 = t := by funext i; simp [drop]
      simp [combine,run,e]
    simp only [Nat.zero_add,zero,← ClassicalGame.scaleL,h extra,score,tapes,total,paid,run,
      Nat.add_zero]
    ac_rfl
  | succ k ih =>
    intro extra
    rw [Nat.succ_add,Nat.succ_add,sumTapes,recurrence]
    have eq : k+l+extra = l+(k+extra) := by omega
    have suffix : total (tapes xs pad (k+l+extra)) g = xs.length^(k+extra)*s := by
      rw [eq,h]
    simp only [head,plus,← ClassicalGame.scaleL,suffix,ih extra,← PointMass.scale,
      Nat.pow_add,Nat.add_mul,Nat.mul_add]
    ac_rfl

#print axioms extend
end LatticePost.Reference.Signer.Sequence
