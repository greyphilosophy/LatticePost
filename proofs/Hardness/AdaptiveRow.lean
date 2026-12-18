import Hardness.BatchBound

/-!
Adaptive row comparison. Check the abstract telescoping identity,
hybrid norm estimate, aggregation and both numerical consequences.
The interpretation as oracle experiments and one-step probability
estimates for the two hybrids are written arguments.
-/
namespace LatticePost.Row
open Lean.Grind PointMass Classical Hidden Adaptive Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable (b : Space I n)

-- A list of slots is stored last first. The two signed terms represent
-- the modified and original response, restricted to the selected address.
section

structure PairStep (I R : Type) [Field R] where
  base : (I → R) → (I → R)
  alt : (I → R) → (I → R)
  plus : (I → R) → (I → R)
  minus : (I → R) → (I → R)
  zero : alt (fun _ => 0) = fun _ => 0
  add : ∀ u v i, alt (fun j => u j + v j) i = alt u i + alt v i
  split : ∀ v i, alt v i = base v i + plus v i - minus v i

variable (u : I → R)
omit [LinearOrder R] [OrderedRing R] in
theorem sumMap (s : PairStep I R) (xs : List (I → R)) (i : I) :
    sum (xs.map s.alt) (fun w => w i) = s.alt (fun j => sum xs (fun w => w j)) i := by
  induction xs with
  | nil => exact (congrFun s.zero i).symm
  | cons x xs ih =>
    change s.alt x i + sum (xs.map s.alt) (fun w => w i) =
      s.alt (fun j => x j + sum xs (fun w => w j)) i
    rw [ih,s.add]

def walk (alt : Bool) : List (PairStep I R) → I → R
  | [] => u
  | s::ss => (if alt then s.alt else s.base) (walk alt ss)

def terms : List (PairStep I R) → List (I → R)
  | [] => []
  | s::ss => s.plus (walk u false ss) :: (fun i => -s.minus (walk u false ss) i) ::
      (terms ss).map s.alt

omit [LinearOrder R] [OrderedRing R] in
theorem termsCount (ss : List (PairStep I R)) : (walk u false ss :: terms u ss).length = 2*ss.length+1 := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [terms,List.length_cons,List.length_map] at *; omega

omit [LinearOrder R] [OrderedRing R] in
theorem telescope (ss : List (PairStep I R)) :
    (fun i => sum (terms u ss) (fun w => w i)) =
      (fun i => walk u true ss i - walk u false ss i) := by
  induction ss with
  | nil =>
    funext i
    change 0 = u i - u i
    grind
  | cons s ss ih =>
    funext i
    change s.plus (walk u false ss) i + (-s.minus (walk u false ss) i +
      sum ((terms u ss).map s.alt) (fun w => w i)) =
        s.alt (walk u true ss) i - s.base (walk u false ss) i
    rw [sumMap,ih]
    have z := s.split (walk u false ss) i
    have lin := s.add (fun j => walk u true ss j - walk u false ss j) (walk u false ss) i
    have eq : (fun j => walk u true ss j - walk u false ss j + walk u false ss j) =
        walk u true ss := by funext j; grind
    rw [eq] at lin
    grind

omit [LinearOrder R] [OrderedRing R] in
theorem reconstruct (ss : List (PairStep I R)) (i : I) :
    walk u true ss i = sum (walk u false ss :: terms u ss) (fun w => w i) := by
  have h := congrFun (telescope u ss) i
  change walk u true ss i = walk u false ss i + sum (terms u ss) (fun w => w i)
  simp only at h
  grind

-- A hybrid need only control the next slot on the reference state.
def Safe (delta : R) : List (PairStep I R) → Prop
  | [] => True
  | s::ss =>
    (∀ x y, sep b (s.alt x) (s.alt y) ≤ sep b x y) ∧
    sep b (s.alt (walk u false ss)) (s.base (walk u false ss)) ≤ delta ∧
    Safe delta ss

theorem hybridWeight (delta : R) (ss : List (PairStep I R)) (ok : Safe b u delta ss) :
    Seeded.weight b ss.length (fun i => walk u true ss i - walk u false ss i) ≤
      Nat.cast ss.length * delta := by
  induction ss with
  | nil =>
    simp only [walk,AddCommGroup.sub_self,Seeded.weightZero,List.length_nil,
      Semiring.natCast_zero,Semiring.zero_mul]
    exact Preorder.le_refl _
  | cons s ss ih =>
    obtain ⟨shrink,one,rest⟩ := ok
    have prev := ih rest
    let x := walk u true ss
    let y := walk u false ss
    let a := fun i => s.alt x i - s.alt y i
    let c := fun i => s.alt y i - s.base y i
    have ha : Seeded.weight b ss.length a ≤ Nat.cast ss.length * delta := by
      exact Preorder.le_trans
        (OrderedRing.mul_le_mul_of_nonneg_left (shrink x y) (nonnegInv ss.length)) prev
    have hc : Seeded.weight b 1 c ≤ delta := by
      have k := cancelInv (R := R) 1 (by decide)
      rw [Semiring.natCast_one,Semiring.mul_one] at k
      rw [Seeded.weight,Semiring.natCast_one,k,Semiring.one_mul]
      exact one
    have add := addWeight b ss.length 1 a c (by
      intro z i
      have eq : x = y := by unfold x y; rw [List.length_eq_zero_iff.mp z]; rfl
      simp only [a,eq,AddCommGroup.sub_self]) (by decide)
    have both := Preorder.le_trans add (OrderedAdd.add_le_add ha hc)
    have eq : (fun i => walk u true (s::ss) i - walk u false (s::ss) i) =
        fun i => a i + c i := by
      funext i
      change s.alt x i - s.base y i = (s.alt x i - s.alt y i) + (s.alt y i - s.base y i)
      grind
    rw [eq,List.length_cons,Semiring.natCast_succ]
    exact Preorder.le_trans both (by grind)

theorem hybrid (delta : R) (ss : List (PairStep I R)) (ok : Safe b u delta ss) :
    sep b (walk u true ss) (walk u false ss) ≤ Nat.cast ss.length * (Nat.cast ss.length * delta) := by
  by_cases h : ss.length = 0
  · rw [List.length_eq_zero_iff.mp h]
    simp only [walk,sep,AddCommGroup.sub_self,energyZero,List.length_nil,Semiring.natCast_zero,
      Semiring.zero_mul]
    exact Preorder.le_refl _
  have p := hybridWeight b u delta ss ok
  rw [Seeded.weight] at p
  have q := OrderedRing.mul_le_mul_of_nonneg_left p (natPos ss.length)
  rw [← Semiring.mul_assoc,CommSemiring.mul_comm (Nat.cast ss.length : R),cancelInv _ (by omega),
    Semiring.one_mul] at q
  exact q

end

-- Cauchy for any finite list of signed branch vectors.
theorem many (xs : List X) (v : X → I → R) :
    weight b xs.length (fun i => sum xs (fun x => v x i)) ≤
      sum xs (fun x => energy (coords b) (v x)) := by
  induction xs with
  | nil =>
    change Seeded.weight b 0 (fun _ => (0:R)) ≤ 0
    rw [Seeded.weightZero]
    exact Preorder.le_refl _
  | cons x xs ih =>
    have h := addWeight b xs.length 1 (fun i => sum xs (fun x => v x i)) (v x)
      (by intro z i; rw [List.length_eq_zero_iff.mp z]; rfl) (by decide)
    have one : weight b 1 (v x) = energy (coords b) (v x) := by
      have k := cancelInv (R := R) 1 (by decide)
      rw [Semiring.natCast_one,Semiring.mul_one] at k
      rw [Seeded.weight,Semiring.natCast_one,k,Semiring.one_mul]
    rw [one] at h
    have comm : (fun i => sum (x::xs) (fun y => v y i)) =
        fun i => sum xs (fun y => v y i) + v x i := by
      funext i
      change v x i + sum xs _ = _
      grind
    rw [comm,List.length_cons]
    change _ ≤ energy (coords b) (v x) + sum xs _
    exact Preorder.le_trans h (by grind)

theorem cauchy (xs : Space X m) (pos : 0 < m) (v : X → I → R) :
    energy (coords b) (fun i => sum xs.xs (fun x => v x i)) ≤
      Nat.cast m * sum xs.xs (fun x => energy (coords b) (v x)) := by
  have h := many b xs.xs v
  rw [Seeded.weight,xs.size] at h
  have step := OrderedRing.mul_le_mul_of_nonneg_left h (natPos m)
  rw [← Semiring.mul_assoc,CommSemiring.mul_comm (Nat.cast m : R),cancelInv _ pos,
    Semiring.one_mul] at step
  exact step

-- Each original signed branch, its prefix-masked intermediate and its
-- clean version live in the same real-coordinate space.
theorem twoChanges (v u z : I → R) :
    2 * energy (coords b) v ≤
      3 * energy (coords b) z + 12 * (sep b v u + sep b u z) := by
  simp only [energy,sep,coords,← scalar,← sumAdd]
  apply sumLe
  intro i
  have s : 0 ≤ (2*v i - 3*z i)^2 := OrderedRing.sq_nonneg
  have t : 0 ≤ (v i - 2*u i + z i)^2 := OrderedRing.sq_nonneg
  have h := OrderedAdd.add_le_add s
    (OrderedRing.mul_le_mul_of_nonneg_left t (show (0:R) ≤ 6 by grind))
  grind

theorem aggregate (xs : Space X m) (pos : 0 < m) (v u z : X → I → R)
    (p : I → R) (split : ∀ i, p i = sum xs.xs (fun x => v x i))
    (scale risk loss : R) (ns : 0 ≤ scale)
    (clean : scale * sum xs.xs (fun x => energy (coords b) (z x)) ≤ Nat.cast m * risk)
    (first : scale * sum xs.xs (fun x => sep b (v x) (u x)) ≤ Nat.cast m * loss)
    (second : scale * sum xs.xs (fun x => sep b (u x) (z x)) ≤ Nat.cast m * loss) :
    2 * (scale * energy (coords b) p) ≤
      Nat.cast m * (Nat.cast m * (3*risk + 24*loss)) := by
  have h := sumLe xs.xs (fun x => twoChanges b (v x) (u x) (z x))
  rw [scalar,sumAdd,scalar,scalar,sumAdd] at h
  have g := cauchy b xs pos v
  rw [← funext split] at g
  have calc1 := OrderedRing.mul_le_mul_of_nonneg_left h ns
  have lo : 2 * (scale * sum xs.xs (fun x => energy (coords b) (v x))) ≤
      Nat.cast m * (3*risk + 24*loss) := by grind
  have calc2 := OrderedRing.mul_le_mul_of_nonneg_left g ns
  have calc3 := OrderedRing.mul_le_mul_of_nonneg_left lo (natPos m)
  grind

def bound (q risk : Nat) := (2*q+1)*((2*q+1)*(3*risk + 24*(4*q^2)))

theorem timed {w r t : Nat} (budget : FullColumn.original w r t ≤ 2^128) :
    r+t ≤ 2^106 := by
  unfold FullColumn.original at budget
  omega

theorem mono {q h : Nat} (cap : q ≤ 2^106) : bound q h ≤ bound (2^106) h := by
  have s := Nat.pow_le_pow_left cap 2
  unfold bound
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))

-- Risk is scaled by 2^512. A blind answer has risk 2^128.
theorem ordered {w r t : Nat} (budget : FullColumn.original w r t ≤ 2^128) :
    bound (r+t) (2^128) * 2^80 < 2 * 2^512 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (mono (timed budget))) (by decide +kernel)

-- Risk 2^296 means probability 2^-216. This inequality is strict.
theorem threshold {w r t : Nat} (budget : FullColumn.original w r t ≤ 2^128) :
    bound (r+t) (2^296) < 2^512 :=
  Nat.lt_of_le_of_lt (mono (timed budget)) (by decide +kernel)

#print axioms termsCount
#print axioms telescope
#print axioms reconstruct
#print axioms hybrid
#print axioms many
#print axioms cauchy
#print axioms twoChanges
#print axioms aggregate
#print axioms timed
#print axioms mono
#print axioms ordered
#print axioms threshold
end
end LatticePost.Row
