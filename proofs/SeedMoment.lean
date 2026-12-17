import SeedEnergy

/-! Track the sum of state differences as well as the sum of their
    squared lengths. Both charges add across projective measurements. -/
namespace LatticePost.Seeded
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
noncomputable section
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

variable (xs : Space X m) (b : Space I n)

def drift (u : I → R) (v : X → I → R) (i : I) :=
  sum xs.xs fun x => u i - v x i

def single (j : Nat) (u : I → R) (v : X → I → R) :=
  sum xs.xs fun x => weight b j (fun i => u i - v x i)

def joint (j : Nat) (u : I → R) (v : X → I → R) :=
  weight b (2*j^2) (drift xs u v)

def reserve (k j : Nat) (u : I → R) (v : X → I → R) :=
  joint xs b j u v + Nat.cast (k-j) * single xs b j u v +
  (2*(Nat.cast k : R)^2 + 2*(Nat.cast (k-j) : R)^2) * energy (coords b) u

theorem start (k : Nat) (u : I → R) :
    reserve xs b k 0 u (fun _ => u) = 4 * (Nat.cast k : R)^2 * energy (coords b) u := by
  have eq : drift xs u (fun _ => u) = fun _ => 0 := by
    funext i; simp only [drift,AddCommGroup.sub_self,sumZero]
  simp only [reserve,joint,single,eq,AddCommGroup.sub_self,sumZero,weightZero,Nat.sub_zero]
  grind

theorem commute (g : Gate (coords (R := R) b)) (u : I → R) (v : X → I → R) :
    drift xs (g.act u) (fun x => g.act (v x)) = g.act (drift xs u v) := by
  funext i
  let e : I → R := fun j => if i = j then 1 else 0
  have pick (w : I → R) : (coords b).ip e w = w i := by
    have eq (j : I) : e j * w j = if i = j then w i else 0 := by
      unfold e; split <;> grind
    simp only [coords,eq,oneAddress]
  rw [← pick (g.act _),g.adj]
  unfold drift
  simp only [← pick (g.act _),g.adj]
  change (sum xs.xs (fun x => sum b.xs (fun j => g.back e j * u j) -
    sum b.xs (fun j => g.back e j * v x j))) = _
  simp only [coords,← sumSub,← scalar]
  rw [exchange]
  apply congrArg (sum b.xs)
  funext j
  apply congrArg (sum xs.xs)
  funext x
  grind

theorem common (j k : Nat) (g : Gate (coords (R := R) b)) (u : I → R) (v : X → I → R) :
    reserve xs b k j (g.act u) (fun x => g.act (v x)) = reserve xs b k j u v := by
  unfold reserve joint single
  rw [commute,Gate.preserve]
  simp only [weight,g.preserve]
  have equal (x : X) : sep b (g.act u) (g.act (v x)) = sep b u (v x) :=
    isometry b g _ _
  unfold sep at equal
  simp only [equal]

theorem split (j k : Nat) (u : I → R) (v : X → I → R) (ys : Space Y l) (lab : I → Y) :
    (sum ys.xs fun y => reserve xs b k j (part lab y u) (fun x => part lab y (v x))) =
    reserve xs b k j u v := by
  have proj (y : Y) : drift xs (part lab y u) (fun x => part lab y (v x)) =
      part lab y (drift xs u v) := by
    funext i
    by_cases eq : lab i = y <;> simp [drift,part,project,eq,AddCommGroup.sub_self,sumZero]
  have d : (sum ys.xs fun y => single xs b j (part lab y u) (fun x => part lab y (v x))) =
      single xs b j u v := by
    unfold single
    rw [exchange]
    apply congrArg (sum xs.xs)
    funext x
    change (sum ys.xs fun y => (Nat.cast j : R)⁻¹ *
      sep b (part lab y u) (part lab y (v x))) = _
    rw [scalar,splitDistance]
    rfl
  simp only [reserve,sumAdd,scalar,d,joint,proj,weight]
  simp only [part,partition]

theorem finish {k j : Nat} (hj : j ≤ k) (u : I → R) (v : X → I → R)
    (ok : j = 0 → ∀ x, v x = u) :
    (sum xs.xs fun x => energy (coords b) u - energy (coords b) (v x)) ≤
      reserve xs b k j u v := by
  have pos : 0 ≤ single xs b j u v := sumPos _ _ (fun _ => weightPos _ _ _)
  have pad := OrderedRing.mul_nonneg (natPos (k-j)) pos
  have a := natLe (R := R) (Nat.pow_le_pow_left hj 2)
  rw [Semiring.natCast_pow,Semiring.natCast_pow] at a
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right a (positiveEnergy b u)
  have h2 := OrderedRing.mul_nonneg (show (0:R) ≤ (Nat.cast (k-j))^2 from OrderedRing.sq_nonneg)
    (positiveEnergy b u)
  have main : (sum xs.xs fun x => energy (coords b) u - energy (coords b) (v x)) ≤
      joint xs b j u v + 2*(Nat.cast j : R)^2 * energy (coords b) u := by
    simp only [joint,weightSum,energy,coords,← sumSub,← scalar,← sumAdd]
    rw [exchange]
    apply sumLe
    intro i
    have p := dual (2*j^2) (drift xs u v i) (u i) (by
      intro z
      have zero : j = 0 := by
        by_cases h : j = 0
        · exact h
        · have := Nat.pow_pos (n := 2) (show 0 < j by omega)
          omega
      simp only [drift,ok zero,AddCommGroup.sub_self,sumZero])
    rw [Semiring.natCast_mul,Semiring.natCast_pow,← Semiring.ofNat_eq_natCast 2] at p
    refine Preorder.le_trans ?_ p
    unfold drift
    rw [← scalar]
    apply sumLe
    intro x
    have : 0 ≤ (u i - v x i)^2 := OrderedRing.sq_nonneg
    grind
  unfold reserve
  grind

theorem nonnegative (k j : Nat) (u : I → R) (v : X → I → R) :
    0 ≤ reserve xs b k j u v := by
  have a : 0 ≤ single xs b j u v := sumPos _ _ (fun _ => weightPos _ _ _)
  have h := OrderedRing.mul_nonneg (natPos (k-j)) a
  have c : 0 ≤ joint xs b j u v := weightPos _ _ _
  have p : 0 ≤ (Nat.cast k : R)^2 := OrderedRing.sq_nonneg
  have q : 0 ≤ (Nat.cast (k-j) : R)^2 := OrderedRing.sq_nonneg
  have d := OrderedRing.mul_nonneg (show (0:R) ≤ 2*(Nat.cast k : R)^2 + 2*(Nat.cast (k-j))^2 by
    grind) (positiveEnergy b u)
  unfold reserve
  grind

#print axioms start
#print axioms common
#print axioms split
#print axioms finish
end
end LatticePost.Seeded
