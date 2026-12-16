import TableBridge

/-! Keep the proposed witness all the way to the direct, polynomial-valued
    oracle. Only the final judge checks the witness. The solver gets no
    access to the oracle other than a read at a labeled input. -/
namespace LatticePost.Bridge
open Classical PointMass ClassicalGame Fork
noncomputable section

variable {X S Y W Z : Type} {q f m d n : Nat}

inductive Plan (X S Y W : Type) : Nat → Nat → Type where
  | stop {q f} (out : Option W) : Plan X S Y W q f
  | read {q f} (x : X) (next : S → Plan X S Y W q f) : Plan X S Y W (q+1) f
  | expand {q f} (s : S) (next : Y → Plan X S Y W q f) : Plan X S Y W q (f+1)

/- Return the input and challenge of an admissible witness.
    An invalid witness gets no score, even for a matching challenge. -/
variable (judge : W → Option (X × Y))

def project {q f : Nat} (p : Plan X S Y W q f) : Client X S Y q f :=
  match p with
  | .stop o => .stop (o.bind judge)
  | .read x k => .read x fun s => project (k s)
  | .expand s k => .expand s fun y => project (k y)

variable (ss : Space S m) (ys : Space Y d) (label : X → Z)

def checkJ (j : Z → Y) (a : Cache X S Y) : Option (X × Y) → Nat
  | none => 0
  | some (x,y) => bit (seen a x = true ∧ j (label x) = y)

/-- The direct experiment has one externally supplied table j. The
    private coins draw seeds and extra expansion replies. A factor d at
    each read pads unused draws to match the denominator of wins. -/
def direct (j : Z → Y) {q f : Nat} (p : Plan X S Y W q f) (a : Cache X S Y) : Nat :=
  match p with
  | .stop o => checkJ label j a (o.bind judge) * volume m d q f
  | .expand s k => total ys.xs (fun y =>
      direct j (k ((a.image s).getD y)) (put a s y))
  | .read x k => total ss.xs fun s =>
      if hit a x s then 0 else
      let u := lookup a x s (j (label x))
      direct j (k u.1) u.2 * d

def aligned (a : Cache X S Y) (pin : Z → Option Y) : Prop :=
  ∀ x, pin (label x) = (a.recorded x).map Prod.snd

variable (inj : ∀ x z, label x = label z → x = z)

include inj in
private theorem extend (a : Cache X S Y) (pin : Z → Option Y)
    (ok : aligned label a pin) (x : X) (s : S) (y : Y) (good : hit a x s = false) :
    aligned label (lookup a x s y).2 (save pin (label x) y) := by
  intro z
  by_cases eq : z = x
  · subst z
    cases e : a.recorded x with
    | none => simp [save,ok x,e,freshReply a x s y e good]
    | some v => simp [save,ok x,e,lookup]
  · have ne : label z ≠ label x := fun h => eq (inj z x h)
    simp only [save,if_neg ne,ok z,lookup]
    split <;> simp [eq]

private theorem saved (a : Cache X S Y) (pin : Z → Option Y)
    (ok : aligned label a pin) (x : X) (s : S) (y : Y) :
    lookup a x s ((pin (label x)).getD y) = lookup a x s y := by
  cases e : a.recorded x <;> simp [ok x,e,lookup]

private theorem checkEq (a : Cache X S Y) (pin : Z → Option Y)
    (ok : aligned label a pin) (j : Z → Y) (o : Option (X × Y)) :
    checkJ label (cover pin j) a o = bit (accepted a o) := by
  rcases o with _|⟨x,y⟩
  · simp [checkJ,bit,accepted]
  cases e : a.recorded x <;> simp [checkJ,bit,accepted,seen,cover,ok x,e]

variable (js : Space (Z → Y) n)

def oracleCount (a : Cache X S Y) (pin : Z → Option Y) (p : Plan X S Y W q f) :=
  total js.xs fun j => direct judge ss ys label (cover pin j) p a

private theorem oneRead (a : Cache X S Y) (pin : Z → Option Y)
    (ok : aligned label a pin) (x : X) (s : S) (k : S → Plan X S Y W q f) :
    total ys.xs (fun y => oracleCount judge ss ys label js
      (lookup a x s y).2 (save pin (label x) y) (k (lookup a x s y).1)) =
    total js.xs (fun j =>
      let u := lookup a x s (cover pin j (label x))
      direct judge ss ys label (cover pin j) (k u.1) u.2 * d) := by
  rw [← scale]
  have h := refresh js ys pin (label x) (fun y j =>
    direct judge ss ys label j (k (lookup a x s y).1) (lookup a x s y).2)
  simp only [saved label a pin ok] at h
  exact h

include inj in
theorem lazyDirect (p : Plan X S Y W q f) (a : Cache X S Y) (pin : Z → Option Y)
    (ok : aligned label a pin) :
    wins ss ys true (project judge p) a*n =
      oracleCount judge ss ys label js a pin p := by
  induction p generalizing a pin with
  | stop o =>
    simp only [project,wins,oracleCount,direct,checkEq label a pin ok,constant,js.size,bit]
    split <;> simp [Nat.mul_comm]
  | expand s k ih =>
    rw [project,wins,scale,oracleCount]
    simp only [direct]
    rw [commute js.xs]
    apply eqSum
    intro y
    exact ih _ (put a s y) pin ok
  | read x k ih =>
    rw [project,wins,scale,oracleCount]
    simp only [direct,Bool.true_and]
    rw [commute js.xs]
    apply eqSum
    intro s
    cases good : hit a x s with
    | true => simp [constant]
    | false =>
      simp only [Bool.false_eq_true,if_false,scale]
      apply Eq.trans _ (oneRead judge ss ys label js a pin ok x s k)
      apply eqSum
      intro y
      exact ih _ _ _ (extend label inj a pin ok x s y good)

/-- One fixed plan, averaged over uniformly sampled direct oracles. -/
def directCount (p : Plan X S Y W q f) :=
  total js.xs fun j => direct judge ss ys label j p empty

include inj in
theorem directTables (p : Plan X S Y W q f) :
    wins ss ys true (project judge p) empty*n =
      directCount judge ss ys label js p :=
  lazyDirect judge ss ys label inj js p empty (fun _ => none) (fun _ => rfl)

#print axioms lazyDirect
#print axioms directTables

include inj in
/-- Direct comparison of complete tables. The left score has denominator
    hN*gN. The direct solver has denominator n*volume. -/
theorem switchTables {hN gN : Nat} (hs : Space (X → S) hN) (gs : Space (S → Y) gN)
    (p : Plan X S Y W q f) :
    count hs gs empty (project judge p) * (volume m d q f*n) * m ≤
      (hN*gN) * (directCount judge ss ys label js p*m + volume m d q f*n*loss q f) := by
  have e := fullTables hs gs ss ys (project judge p) empty initial
  have j := directTables judge ss ys label inj js p
  have le := seedToPolynomial ss ys (project judge p)
  rw [← Nat.mul_assoc _ (volume m d q f),← e,← j]
  refine Nat.le_trans ?_ (Nat.le_trans (Nat.mul_le_mul_left (hN*gN*n) le) ?_)
  · exact Nat.le_of_eq (by ac_rfl)
  · rw [Nat.mul_add,Nat.mul_add]
    exact Nat.le_of_eq (by ac_rfl)

#print axioms switchTables

end
end LatticePost.Bridge
