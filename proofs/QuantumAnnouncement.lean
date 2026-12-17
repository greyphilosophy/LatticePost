import QuantumRejection

/-!
Adaptive announcement via a change of variables in the oracle table.
This gives a weaker query dependence than the published reprogramming
bound. It permits an arbitrary test depending on the full fresh draw.
-/
namespace LatticePost.Hidden
open Lean.Grind PointMass Classical
noncomputable section
attribute [local instance] Semiring.natCast
variable {R X D I M : Type} {n m k : Nat} [CommRing R] [LinearOrder R] [OrderedRing R]

section
omit [LinearOrder R] [OrderedRing R]

theorem scalar (ds : List D) (s : R) (f : D → R) :
    sum ds (fun d => s * f d) = s * sum ds f := by
  induction ds with
  | nil => simp only [sum,List.map_nil,List.foldr_nil]; grind
  | cons d ds ih =>
    change s * f d + sum ds _ = s * (f d + sum ds f)
    rw [ih,Semiring.left_distrib]

theorem copies (ds : List D) (s : R) :
    sum ds (fun _ => s) = Nat.cast ds.length * s := by
  induction ds with
  | nil => simp only [sum,List.map_nil,List.foldr_nil,List.length_nil,Semiring.natCast_zero]; grind
  | cons d ds ih =>
    change s + sum ds _ = _
    rw [ih,List.length_cons,Semiring.natCast_succ]
    grind
end

variable (b : Space I n)
def sep (a c : I → R) := energy (coords b) (fun i => a i - c i)

theorem positiveEnergy (v : I → R) : 0 ≤ energy (coords b) v := by
  rw [← sumZero (R := R) b.xs]
  apply sumLe
  intro i
  have : 0 ≤ (v i)^2 := OrderedRing.sq_nonneg
  grind

theorem squareIdentity (a c : I → R) :
    sep b a c + ((coords b).ip a c + (coords b).ip a c) =
      energy (coords b) a + energy (coords b) c := by
  simp only [sep,energy,coords,← sumAdd]
  apply congrArg (sum b.xs)
  funext i
  grind

/-- The final test can depend on which branch and which draw occurred.
    No factor depending on the number of possible classical outcomes. -/
theorem eventGap (e : Op (coords b)) (a c : I → R) (s : R) (hs : 0 ≤ s) :
    s * (probability e a - probability e c) ≤
      energy (coords b) a + s^2 * sep b a c := by
  let v := e.back (e.act a)
  have h := (coords b).dist (e.act a) (e.act c)
  rw [e.adj] at h
  have e1 := e.adj (e.act a) a
  have gap : probability e a - probability e c ≤
      2 * ((coords b).ip v a - (coords b).ip v c) := by
    unfold v probability energy
    grind
  have first := OrderedRing.mul_le_mul_of_nonneg_left gap hs
  have back := Preorder.le_trans (e.reverse (e.act a)) (e.forward a)
  refine Preorder.le_trans first ?_
  refine Preorder.le_trans (b := energy (coords b) v + s^2 * sep b a c) ?_ (by unfold v; grind)
  simp only [energy,sep,coords,← negSum,← scalar,← sumAdd,show ∀ x y : R, x - y = x + -y from by intros; grind]
  apply sumLe
  intro i
  have : 0 ≤ (v i - s*(a i - c i))^2 := OrderedRing.sq_nonneg
  grind

variable {b}

theorem sumDistance (xs : Space X m) (u : I → R) (qs : List (Query b R X))
    (ok : energy (coords b) u ≤ 1) :
    sum xs.xs (fun x => sep b (refRun u (qs.map (slot xs))) (altRun u x (qs.map (slot xs)))) ≤
      4 * (Nat.cast qs.length : R)^2 := by
  let ss := qs.map (slot xs)
  let a := refRun u ss
  have h := common u ok ss a (smallRef u ok ss)
  have bound := OrderedRing.mul_le_mul_of_nonneg_left h (show (0:R) ≤ 2 by grind)
  rw [show ss.length = qs.length from List.length_map _] at bound
  refine Preorder.le_trans ?_ (Preorder.le_trans bound (by grind))
  unfold difference
  rw [← scalar]
  apply sumLe
  intro x
  have eq : energy (coords b) a = energy (coords b) (altRun u x ss) := sameEnergy xs u qs x
  have sq := squareIdentity b a (altRun u x ss)
  rw [← eq] at sq
  unfold energy at sq
  change sep b a (altRun u x ss) ≤ 2 * ((coords b).ip a a - (coords b).ip a (altRun u x ss))
  grind

def part (label : I → M) (j : M) (u : I → R) := project (fun i => label i = j) u

theorem splitDistance (ms : Space M k) (label : I → M) (a c : I → R) :
    sum ms.xs (fun j => sep b (part label j a) (part label j c)) = sep b a c := by
  refine Eq.trans ?_ (partition b ms label (fun i => a i - c i))
  apply congrArg (sum ms.xs)
  funext j
  unfold sep part
  apply congrArg (energy (coords b))
  funext i
  unfold project
  split <;> grind

theorem atomSum (xs : Space X m) (ds : List D) (pt : D → X) (p : Nat)
    (h : ClassicalGame.Atom ds pt p) (f : X → R) (pos : ∀ x, 0 ≤ f x) :
    sum ds (fun d => f (pt d)) ≤ Nat.cast p * sum xs.xs f := by
  have eq := regroup xs ds pt (fun _ => True) f
  simp only [if_true] at eq
  rw [eq,← scalar]
  apply sumLe
  intro x
  apply OrderedRing.mul_le_mul_of_nonneg_right _ (pos x)
  apply natLe
  simpa only [massAtReject,true_and] using h x

variable (xs : Space X m) (ms : Space M k) (ds : List D) (label : I → M)
    (pt : M → D → X) (p : Nat) (atom : ∀ j, ClassicalGame.Atom ds (pt j) p)
    (u : I → R) (qs : List (Query b R X)) (ok : energy (coords b) u ≤ 1)

include atom in
theorem adaptiveDistance (a : I → R) (c : X → I → R) :
    sum ms.xs (fun j => sum ds (fun d => sep b (part label j a) (part label j (c (pt j d))))) ≤
      Nat.cast p * sum xs.xs (fun x => sep b a (c x)) := by
  have per (j : M) := atomSum xs ds (pt j) p (atom j)
    (fun x => sep b (part label j a) (part label j (c x))) (fun _ => positiveEnergy b _)
  refine Preorder.le_trans (sumLe ms.xs per) ?_
  rw [scalar,exchange]
  simp only [splitDistance]
  exact Preorder.le_refl _

include atom ok in
/-- One adaptive instruction, after reindexing the fresh table entry.
    With positive s, dividing by s times the number of draws gives
    1/s + 4 s q² p / |D|. This test can see the entire draw d. -/
theorem announced (e : M → D → Op (coords b)) (s : R) (hs : 0 ≤ s) :
    let a := refRun u (qs.map (slot xs))
    let c := fun x => altRun u x (qs.map (slot xs))
    sum ms.xs (fun j => sum ds (fun d => s *
      (probability (e j d) (part label j a) - probability (e j d) (part label j (c (pt j d)))))) ≤
      Nat.cast ds.length + s^2 * (Nat.cast p * (4 * (Nat.cast qs.length : R)^2)) := by
  let a := refRun u (qs.map (slot xs))
  let c := fun x => altRun u x (qs.map (slot xs))
  have per (j : M) (d : D) :=
    eventGap b (e j d) (part label j a) (part label j (c (pt j d))) s hs
  refine Preorder.le_trans (sumLe ms.xs (fun j => sumLe ds (per j))) ?_
  simp only [sumAdd,copies,scalar]
  have energySum : sum ms.xs (fun j => energy (coords b) (part label j a)) ≤ 1 := by
    unfold part
    rw [partition]
    exact smallRef u ok _
  have left := OrderedRing.mul_le_mul_of_nonneg_left energySum (natPos ds.length)
  have dist := Preorder.le_trans (adaptiveDistance (b := b) xs ms ds label pt p atom a c)
    (OrderedRing.mul_le_mul_of_nonneg_left (sumDistance xs u qs ok) (natPos p))
  have right := OrderedRing.mul_le_mul_of_nonneg_left dist
    (show 0 ≤ s^2 from OrderedRing.sq_nonneg)
  rw [Semiring.mul_one] at left
  exact OrderedAdd.add_le_add left right

#print axioms eventGap
#print axioms sumDistance
#print axioms adaptiveDistance
#print axioms announced
end
end LatticePost.Hidden
