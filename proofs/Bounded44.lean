import Challenge44

/-! Exact counts for fixed challenge and expansion tables with both
finite buffers. The count uses the full relation and is not an efficient
sampler. No averaging over matrices, keys or hash tables is needed. -/

namespace LatticePost.Sign44
open PointMass Classical
open Stream (enough)
noncomputable section

abbrev Expansion := Seeds → Option Challenge
abbrev Result := Option (Option Signature)

def boundedExpansion (s : Seeds → Signs) (x : Seeds → Chunk) : Expansion :=
  fun v => expand (s v) (x v)

/-- This placeholder is unobservable. A failed expansion is always fatal. -/
def extend (g : Expansion) : Expand :=
  fun v => (g v).getD ⟨List.ofFn (fun i : Fin 39 => (⟨i.val,by omega⟩,false)),List.length_ofFn⟩

def report (g : Expansion) (v : Seeds) (out : Option Signature) : Result :=
  if (g v).isSome then some out else none

/-- Outer none = fatal, some none = retry, some (some s) = release. -/
def run (a : Matrix) (sk : Secrets) (g : Expansion) (m : Msg) (h : Oracle)
    (x : RandomMask) : Result :=
  (sampleWords m.idx x).bind fun z =>
    let v := h (m.mu,encode (image a (draw m.lo z)))
    report g v (check (w := width m.idx) a sk (extend g) m.lo z v)

private theorem seedEq (a : Matrix) (sk : Secrets) (f : Expand) (m : Msg)
    (h : Oracle) (d : Bundle) (s : Signature)
    (hs : lookup a sk f m h d = some s) : s.1 = h (point a m d) := by
  simp only [lookup,honest,check,after] at hs
  split at hs <;> try contradiction
  split at hs <;> try contradiction
  cases hs
  rfl

/-- Count every mask as a retry or a fatal error at its real seed.
    Replace the baseline weight on exactly the consistent successes. -/
def offsetCount (a : Matrix) (t : Full) (g : Expansion) (m : Msg)
    (h : Oracle) (test : Result → Nat) :=
  let base := fun v => test (report g v none)
  total bundles.xs (fun d => base (h (point a m d))) +
    releaseCount a t (extend g) m h (fun s => test (report g s.1 (some s))) -
    releaseCount a t (extend g) m h (fun s => base s.1)

theorem offsetLaw (a : Matrix) (sk : Secrets) (g : Expansion) (m : Msg)
    (h : Oracle) (test : Result → Nat) :
    total bundles.xs (fun d => test (report g (h (point a m d))
      (lookup a sk (extend g) m h d))) = offsetCount a (relation a sk) g m h test := by
  unfold offsetCount
  dsimp only
  rw [← fixedReleases, ← fixedReleases]
  refine Nat.eq_sub_of_add_eq ?_
  rw [← plus, ← plus]
  apply congrArg (total bundles.xs)
  funext d
  cases eq : lookup a sk (extend g) m h d with
  | none => rfl
  | some s => rw [paid, paid, seedEq _ _ _ _ _ _ _ eq, Nat.add_comm]

def trialCount (a : Matrix) (t : Full) (g : Expansion) (m : Msg) (h : Oracle)
    (test : Result → Nat) :=
  (total maskTapes.xs fun x =>
    if enough (maskWord m.idx) 1024 x then offsetCount a t g m h test
    else bundles.xs.length * test none) / bundles.xs.length

/-- One count per raw tape. Even fatal and retry events are exact. -/
theorem boundedLaw (a : Matrix) (sk : Secrets) (g : Expansion) (m : Msg)
    (h : Oracle) (test : Result → Nat) :
    total maskTapes.xs (fun x => test (run a sk g m h x)) =
      trialCount a (relation a sk) g m h test := by
  let pay := fun o : Option (Mask (source m.idx)) => test (o.bind fun z =>
    let v := h (m.mu,encode (image a (draw m.lo z)))
    report g v (check (w := width m.idx) a sk (extend g) m.lo z v))
  have hx := wordLaw m.idx pay
  unfold trialCount
  refine Eq.trans (Nat.mul_div_cancel (total maskTapes.xs (fun x => pay (sampleWords m.idx x))) nonempty).symm ?_
  rw [hx]
  apply congrArg (· / bundles.xs.length)
  apply congrArg (total maskTapes.xs)
  funext x
  split
  · exact offsetLaw a sk g m h test
  · rw [constant]
    rfl

abbrev FiniteTest := ClassicalGame.Play Input Seeds Msg (Option Signature)

/-- Count full adaptive tests. A caller can stop on a fatal error or a retry
    limit. Padding unused tapes gives a denominator of |maskTapes|^t for a
    test with at most t attempts on every path. -/
def transcript (h : Oracle) (countTrial : Msg → (Result → Nat) → Nat) :
    FiniteTest → Nat → Nat
  | .stop win, t => if win then maskTapes.xs.length^t else 0
  | .ask x k, t => transcript h countTrial (k (h x)) t
  | .sign m k, t => countTrial m (fun out => transcript h countTrial (k out) (t-1))

/-- The count with actual raw words equals a function of A, full t and
    the two fixed tables. The continuation may depend on all three outcomes. -/
theorem boundedTranscript (a : Matrix) (sk : Secrets) (g : Expansion)
    (h : Oracle) (p : FiniteTest) (t : Nat) :
    transcript h (fun m test => total maskTapes.xs (fun x => test (run a sk g m h x))) p t =
      transcript h (fun m => trialCount a (relation a sk) g m h) p t := by
  exact congrArg (fun countTrial => transcript h countTrial p t)
    (funext fun m => funext (boundedLaw a sk g m h))

#print axioms boundedTranscript
#print axioms offsetLaw
#print axioms boundedLaw

end
end LatticePost.Sign44
