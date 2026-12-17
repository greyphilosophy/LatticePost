import QuantumMean

/-!
A distance budget for a tree of subnormalized quantum states. At time
c (starting at 1) with final clock N, the potential is
  (N/c) D + 4 N (N-c) E.
D sums squared distances from one reference state to the alternatives
indexed by the changed address. E is the reference branch probability.
-/
namespace LatticePost.Adaptive
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform
noncomputable section
attribute [local instance] Semiring.natCast
variable {R I X Y : Type} {n k : Nat} [CommRing R] [LinearOrder R] [OrderedRing R]

variable [Fractions R]

def room (N c : Nat) (e d : R) :=
  Nat.cast N * (Fractions.inv c * d + 4 * (Nat.cast N - Nat.cast c) * e)

theorem roomAdd (N c : Nat) (xs : List X) (e d : X → R) :
    sum xs (fun i => room N c (e i) (d i)) = room N c (sum xs e) (sum xs d) := by
  simp only [room,scalar,sumAdd]

theorem roomFloor {N c : Nat} (pos : 0 < c) (le : c ≤ N) {e d : R}
    (he : 0 ≤ e) (hd : 0 ≤ d) : d ≤ room N c e d := by
  have h := natLe (R := R) le
  have hh := OrderedRing.mul_le_mul_of_nonneg_right h
    (OrderedRing.mul_nonneg (Fractions.pos c) hd)
  have eq : Nat.cast c * (Fractions.inv c * d) = d := by
    rw [← Semiring.mul_assoc,CommSemiring.mul_comm (Nat.cast c : R),Fractions.cancel _ pos,
        Semiring.one_mul]
  rw [eq] at hh
  have nd : 0 ≤ (Nat.cast N : R) - Nat.cast c := by grind
  have hn := OrderedRing.mul_nonneg (natPos N)
    (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind : (0:R) ≤ 4) nd) he)
  rw [room,Semiring.left_distrib]
  grind

theorem roomStep {N c : Nat} (pos : 0 < c) (e d w : R)
    (h : Nat.cast c * w ≤ (Nat.cast c + 1) * d + 4 * Nat.cast c * (Nat.cast c + 1) * e) :
    room N (c+1) e w ≤ room N c e d := by
  have hc := Fractions.cancel (R := R) c pos
  have hn := Fractions.cancel (R := R) (c+1) (by omega)
  rw [Semiring.natCast_succ] at hn
  have hh := OrderedRing.mul_le_mul_of_nonneg_left h
    (OrderedRing.mul_nonneg (Fractions.pos c) (Fractions.pos (c+1)))
  have scale (a b x y : R) (hx : a*x = 1) (hy : b*y = 1) :
      a*b*(x*w) = b*w ∧ a*b*(y*d + 4*x*y*e) = a*d + 4*e := by
    have first : a*b*(x*w) = a*x*(b*w) := by grind
    have second : a*b*(y*d + 4*x*y*e) = b*y*(a*d) + (a*x)*(b*y)*(4*e) := by grind
    rw [first,second,hx,hy]
    grind
  obtain ⟨f,g⟩ := scale _ _ _ _ hc hn
  rw [f,g] at hh
  unfold room
  rw [Semiring.natCast_succ]
  apply OrderedRing.mul_le_mul_of_nonneg_left _ (natPos N)
  grind

variable (b : Space I n)
abbrev VecR (I R : Type) := I → R
def spread (u : I → R) (v : Input → I → R) :=
  sum addresses.xs fun x => sep b u (v x)
def budget (N c : Nat) (u : I → R) (v : Input → I → R) :=
  room N c (energy (coords b) u) (spread b u v)

theorem floorBudget {N c : Nat} (pos : 0 < c) (le : c ≤ N)
    (u : I → R) (v : Input → I → R) :
    spread b u v ≤ budget b N c u v :=
  roomFloor pos le (positiveEnergy b u)
    (sumPos _ _ (fun _ => positiveEnergy b _))

omit [Fractions R] in
theorem spreadNonneg (u : I → R) (v : Input → I → R) :
    0 ≤ spread b u v := sumPos _ _ (fun _ => positiveEnergy b _)

theorem budgetNonneg {N c : Nat} (pos : 0 < c) (le : c ≤ N)
    (u : I → R) (v : Input → I → R) :
    0 ≤ budget b N c u v :=
  Preorder.le_trans (spreadNonneg b u v) (floorBudget b pos le u v)

theorem splitBudget (N c : Nat) (u : I → R) (v : Input → I → R)
    (ms : Space X k) (lab : I → X) :
    sum ms.xs (fun j => budget b N c (part lab j u) (fun x => part lab j (v x))) =
      budget b N c u v := by
  unfold budget spread
  rw [roomAdd,exchange]
  simp only [splitDistance]
  unfold part
  rw [partition]

omit [Fractions R] in
theorem triangle (u z w : I → R) (c : R) :
    c * sep b u w ≤ (c+1) * sep b z w + c*(c+1) * sep b u z := by
  simp only [sep,energy,coords,← scalar,← sumAdd]
  apply sumLe
  intro i
  have : 0 ≤ (c*(u i - z i) - (z i - w i))^2 := OrderedRing.sq_nonneg
  grind

omit [Fractions R] in
theorem isometry (g : Gate (coords (R := R) b)) (u v : I → R) :
    sep b (g.act u) (g.act v) = sep b u v := by
  have pull (w : I → R) : (coords b).ip w (g.act (fun i => u i - v i)) =
      (coords b).ip w (g.act u) - (coords b).ip w (g.act v) := by
    rw [g.adj,g.adj,g.adj]
    simp only [coords,← sumSub]
    apply congrArg (sum b.xs)
    funext i
    grind
  let a := g.act (fun i => u i - v i)
  let d := fun i => g.act u i - g.act v i
  have eq (w : I → R) : (coords b).ip w a = (coords b).ip w d := by
    unfold a d
    rw [pull]
    simp only [coords,← sumSub]
    apply congrArg (sum b.xs)
    funext i
    grind
  have flip : (coords b).ip a d = (coords b).ip d a := by
    apply congrArg (sum b.xs)
    funext i
    grind
  exact (eq d).symm.trans (flip.symm.trans ((eq a).symm.trans (g.preserve _)))

omit [Fractions R] in
theorem localDistance (u w : I → R) (good : energy (coords b) u = energy (coords b) w) :
    sep b u w ≤ 4 * energy (coords b) u := by
  have h := (coords b).dist ((coords b).opposite u) w
  rw [(coords b).flip,(coords b).same] at h
  have eq := squareIdentity b u w
  unfold energy at *
  grind

#print axioms roomStep
#print axioms splitBudget
#print axioms isometry
end
end LatticePost.Adaptive
