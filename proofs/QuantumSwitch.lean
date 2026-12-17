import QuantumTail

/-! Swap one actual signing call with a fresh-seed call, preserving the measured prefix. -/
namespace LatticePost.Adaptive
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform
noncomputable section
attribute [local instance] Semiring.natCast
variable {R I X Y : Type} {n k : Nat} [CommRing R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n} {N c t : Nat}

abbrev History (I R : Type) := Oracle → I → R

def replace (h : Oracle) (z : Seeds) (x : Input) := ClassicalStep.put h x z

theorem localWrite (h : Oracle) (z : Seeds) : Near h (replace h z) := by
  intro x i ne
  simp only [replace,ClassicalStep.put,if_neg ne]

def switch (x : Input) (p : Oracle × Seeds) := (replace p.1 p.2 x,p.1 x)

theorem twice (x : Input) (p : Oracle × Seeds) : switch x (switch x p) = p := by
  apply Prod.ext
  · funext y
    by_cases e : y = x <;> simp [switch,replace,ClassicalStep.put,e]
  · simp [switch,replace,ClassicalStep.put]

theorem restore (h : Oracle) (z : Seeds) (x : Input) :
    ClassicalStep.put (replace h z x) x (h x) = h :=
  congrArg Prod.fst (twice x (h,z))

variable [Fractions R]

/-- The fresh draw uses only the message at this node. All earlier
    table-dependent information is retained in the state family U. -/
def old (r : Scheme) (m : Wide.Msg) (next : Option Signature → PlayQ b R)
    (U : History I R) (d : Wide.Bundle) (h : Oracle) :=
  play (fresh r) (next (r.check m d (h (r.point m d)))) h (U h)

def newTrial (r : Scheme) (m : Wide.Msg) (next : Option Signature → PlayQ b R)
    (U : History I R) (d : Wide.Bundle) (h : Oracle) (z : Seeds) :=
  let ans := fresh r m d z h
  play (fresh r) (next ans.1) ans.2 (U h)

def loss (r : Scheme) (m : Wide.Msg) (next : Option Signature → PlayQ b R)
    (U : History I R) (s : R) (h : Oracle) (z : Seeds) (d : Wide.Bundle) :=
  let x := r.point m d
  s * (old r m next U d h - newTrial r m next U d (replace h z x) (h x))

def extra (r : Scheme) (p : PlayQ b R) (U : History I R)
    (s : R) (h : Oracle) (z : Seeds) (x : Input) :=
  s^2 * sep b (U h) (U (replace h z x)) +
    penalty r p s h (replace h z x) (U h) (U (replace h z x))

theorem extraPos (r : Scheme) (p : PlayQ b R) (U : History I R)
    (s : R) (h : Oracle) (z : Seeds) (x : Input) :
    0 ≤ extra r p U s h z x := by
  have a : 0 ≤ s^2 * sep b (U h) (U (replace h z x)) :=
    OrderedRing.mul_nonneg OrderedRing.sq_nonneg (positiveEnergy b _)
  have c : 0 ≤ penalty r p s h (replace h z x) (U h) (U (replace h z x)) := upPos _
  unfold extra
  grind

/-- The new table in a successful, reindexed trial is exactly h. On
    rejection it is the changed table, with a common continuation. -/
theorem perDraw (r : Scheme) (m : Wide.Msg) (next : Option Signature → PlayQ b R)
    (U : History I R) (s : R) (hs : 0 ≤ s) (h : Oracle) (z : Seeds) (d : Wide.Bundle) :
    loss r m next U s h z d ≤ energy (coords b) (U h) +
      extra r (next none) U s h z (r.point m d) := by
  let x := r.point m d
  let g := replace h z x
  have a : 0 ≤ s^2 * sep b (U h) (U g) :=
    OrderedRing.mul_nonneg OrderedRing.sq_nonneg (positiveEnergy b _)
  have c : 0 ≤ penalty r (next none) s h g (U h) (U g) := upPos _
  unfold loss old newTrial extra
  cases e : r.check m d (h (r.point m d)) with
  | none =>
    have bound : s * (play (fresh r) (next none) h (U h) - play (fresh r) (next none) g (U g)) -
        energy (coords b) (U h) ≤ penalty r (next none) s h g (U h) (U g) := upLe _
    simp only [fresh,send,e]
    unfold g x at *
    grind
  | some result =>
    have bound := commonTail (fresh r) (next (some result)) h (U h) (U g) s hs
    simp only [fresh,send,e,restore]
    unfold g x at *
    grind

theorem extraSum (r : Scheme) (p : PlayQ b R) (fit : FitsQ N (c+1) t p)
    (hc : 0 < c) (le : c < N) (U : History I R) (s : R) (hs : 0 ≤ s)
    (h : Oracle) (z : Seeds) :
    sum addresses.xs (extra r p U s h z) ≤
      2 * s^2 * budget b N c (U h) (fun x => U (replace h z x)) := by
  let v := fun x => U (replace h z x)
  have a := OrderedRing.mul_le_mul_of_nonneg_left
    (floorBudget b hc (Nat.le_of_lt le) (U h) v) (show 0 ≤ s^2 from OrderedRing.sq_nonneg)
  have f := tail r p fit (Nat.succ_pos c) s hs h _ (localWrite h z) (U h) v
  have g := OrderedRing.mul_le_mul_of_nonneg_left (tick b N c hc (U h) v)
    (show 0 ≤ s^2 from OrderedRing.sq_nonneg)
  unfold spread at a
  unfold extra
  rw [sumAdd,scalar]
  refine Preorder.le_trans (OrderedAdd.add_le_add a (Preorder.le_trans f g)) ?_
  unfold v
  grind

def rate (p : Nat) : R := Fractions.inv Wide.bundles.xs.length * Nat.cast p
theorem ratePos (p : Nat) : 0 ≤ (rate p : R) :=
  OrderedRing.mul_nonneg (Fractions.pos _) (natPos _)

def fee (b : Space I n) (N c : Nat) (s : R) (p : Nat) (U : History I R)
    (h : Oracle) (z : Seeds) :=
  energy (coords b) (U h) + (rate p * (2 * s^2)) *
    budget b N c (U h) (fun x => U (replace h z x))

theorem trialBound (r : Scheme) (m : Wide.Msg) (p : Nat) (atom : Atom Wide.bundles.xs (r.point m) p)
    (next : Option Signature → PlayQ b R) (fit : FitsQ N (c+1) t (next none))
    (hc : 0 < c) (le : c < N) (U : History I R) (s : R) (hs : 0 ≤ s)
    (h : Oracle) (z : Seeds) :
    avg Wide.bundles.xs (loss r m next U s h z) ≤ fee b N c s p U h z := by
  have one := avgLe Wide.bundles.xs (perDraw r m next U s hs h z)
  rw [avgAdd,avgConst _ Wide.nonempty] at one
  have dist := atomSum addresses Wide.bundles.xs (r.point m) p
    (transportAtom _ _ _ _ _ atom) (extra r (next none) U s h z) (extraPos _ _ _ _ _ _)
  have bound := Preorder.le_trans dist (OrderedRing.mul_le_mul_of_nonneg_left
    (extraSum r (next none) fit hc le U s hs h z) (natPos p))
  refine Preorder.le_trans one (OrderedAdd.add_le_add (Preorder.le_refl _) ?_)
  unfold avg
  refine Preorder.le_trans (OrderedRing.mul_le_mul_of_nonneg_left bound (Fractions.pos _)) ?_
  unfold rate
  simp only [Semiring.mul_assoc]
  exact Preorder.le_refl _

#print axioms twice
#print axioms perDraw
#print axioms trialBound
end
end LatticePost.Adaptive
