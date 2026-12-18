import Hardness.AdaptiveRow

/-!
History-dependent selection of the signed terms. For one fixed real
success coordinate, list the plus and signed minus terms in chronological
order, then the terminal term. A count records the ambiguous slots strictly
before the first certain hit, or all ambiguous slots if there is no hit.
The interpretation of a retained classical record requires a separate argument.
-/
namespace LatticePost.Records
open Lean.Grind PointMass Classical Hidden Adaptive Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m : Nat} [Field R] [LinearOrder R] [OrderedRing R]

-- 'hit' sees a whole occurrence. The signed minus cancels the remaining
-- suffix, whose value would be y. No occurrence is added by 'miss'.
inductive Track : Nat → R → List R → Prop where
  | done (a : R) : Track 0 a [a]
  | hit {t : Nat} {y : R} {zs : List R} (a : R) :
      Track t y zs → Track 0 a (a :: (-y) :: zs)
  | miss {t : Nat} {y : R} {zs : List R} :
      Track t y zs → Track t y (0 :: 0 :: zs)
  | mixed {t : Nat} {y : R} {zs : List R} (a b : R) :
      Track t y zs → Track (t+1) (a+(b+y)) (a :: b :: zs)

omit [LinearOrder R] [OrderedRing R] in
theorem reconstruct {t : Nat} {y : R} {zs : List R} (ht : Track t y zs) :
    sum zs id = y := by
  induction ht with
  | done a => change a + 0 = a; grind
  | hit a _ ih => change a + (_ + sum _ id) = a; rw [ih]; grind
  | miss _ ih => change 0 + (0 + sum _ id) = _; rw [ih]; grind
  | mixed a b _ ih => change a + (b + sum _ id) = _; rw [ih]

private theorem positive (zs : List R) : 0 ≤ sum zs (fun a => a*a) := by
  apply sumPos
  intro a
  have : 0 ≤ a^2 := OrderedRing.sq_nonneg
  grind

theorem select {t : Nat} {y : R} {zs : List R} (ht : Track t y zs) :
    ∃ ys : List R, ys.length = 2*t+1 ∧ sum ys id = y ∧
      sum ys (fun a => a*a) ≤ sum zs (fun a => a*a) := by
  induction ht with
  | done a => exact ⟨[a],rfl,by change a + 0 = a; grind,Preorder.le_refl _⟩
  | @hit t y zs a _ _ =>
    refine ⟨[a],rfl,by change a + 0 = a; grind,?_⟩
    change a*a + 0 ≤ a*a + ((-y)*(-y) + sum zs (fun z => z*z))
    have := positive zs
    have : 0 ≤ y^2 := OrderedRing.sq_nonneg
    grind
  | miss _ ih =>
    obtain ⟨ys,len,sm,ineq⟩ := ih
    refine ⟨ys,len,sm,?_⟩
    change _ ≤ 0*0 + (0*0 + sum _ (fun z => z*z))
    grind
  | mixed a b _ ih =>
    obtain ⟨ys,len,sm,ineq⟩ := ih
    refine ⟨a::b::ys,by simp only [List.length_cons]; omega,?_,?_⟩
    · change a + (b + sum ys id) = _
      rw [sm]
    · change a*a + (b*b + sum ys (fun z => z*z)) ≤ a*a + (b*b + sum _ (fun z => z*z))
      grind

private def singleton : Space Unit 1 where
  xs := [()]
  size := rfl
  once := by simp
  all := by simp

theorem oneCoordinate {t h : Nat} {y : R} {zs : List R}
    (ht : Track t y zs) (cap : t ≤ h) :
    y*y ≤ Nat.cast (2*h+1) * sum zs (fun a => a*a) := by
  obtain ⟨ys,len,sm,ineq⟩ := select ht
  have h1 := Row.many singleton ys (fun a _ => a)
  simp only [Seeded.weight,energy,coords,singleton,sum,List.map_cons,List.foldr_cons,
      List.map_nil,List.foldr_nil,Semiring.add_zero] at h1
  change (Nat.cast ys.length : R)⁻¹ * (sum ys id * sum ys id) ≤ sum ys (fun a => a*a) at h1
  rw [sm,len] at h1
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_trans h1 ineq) (natPos (2*t+1))
  rw [← Semiring.mul_assoc,CommSemiring.mul_comm (Nat.cast (2*t+1) : R),
      cancelInv _ (by omega),Semiring.one_mul] at h2
  exact Preorder.le_trans h2
    (OrderedRing.mul_le_mul_of_nonneg_right (natLe (by omega)) (positive zs))

variable (b : Space I n)

theorem byHistory (slots : List X) (v : X → I → R) (p : I → R) (h : Nat)
    (track : ∀ i, ∃ t, t ≤ h ∧ Track t (p i) (slots.map (fun x => v x i))) :
    energy (coords b) p ≤
      Nat.cast (2*h+1) * sum slots (fun x => energy (coords b) (v x)) := by
  simp only [energy,coords]
  rw [Hidden.exchange slots,← scalar]
  apply sumLe
  intro i
  obtain ⟨t,cap,ht⟩ := track i
  have z := oneCoordinate ht cap
  simpa only [sum,List.map_map,Function.comp_def] using z

theorem aggregate (slots : Space X m) (v u z : X → I → R) (p : I → R) (h : Nat)
    (track : ∀ i, ∃ t, t ≤ h ∧ Track t (p i) (slots.xs.map (fun x => v x i)))
    (scale risk loss : R) (ns : 0 ≤ scale)
    (clean : scale * sum slots.xs (fun x => energy (coords b) (z x)) ≤ Nat.cast m * risk)
    (first : scale * sum slots.xs (fun x => sep b (v x) (u x)) ≤ Nat.cast m * loss)
    (second : scale * sum slots.xs (fun x => sep b (u x) (z x)) ≤ Nat.cast m * loss) :
    2 * (scale * energy (coords b) p) ≤
      Nat.cast (2*h+1) * (Nat.cast m * (3*risk + 24*loss)) := by
  have a := sumLe slots.xs (fun x => Row.twoChanges b (v x) (u x) (z x))
  rw [scalar,sumAdd,scalar,scalar,sumAdd] at a
  have g := byHistory b slots.xs v p h track
  have calc1 := OrderedRing.mul_le_mul_of_nonneg_left a ns
  have lo : 2 * (scale * sum slots.xs (fun x => energy (coords b) (v x))) ≤
      Nat.cast m * (3*risk + 24*loss) := by grind
  have calc2 := OrderedRing.mul_le_mul_of_nonneg_left g ns
  have calc3 := OrderedRing.mul_le_mul_of_nonneg_left lo (natPos (2*h+1))
  grind

-- With no assumptions beyond the scalar recurrences, h mixed slots and
-- a zero terminal term can align perfectly, or cancel pair by pair.
def pairs (a b : R) : Nat → List R
  | 0 => [0]
  | t+1 => a :: b :: pairs a b t

omit [LinearOrder R] [OrderedRing R] in
theorem mixedTrace (a b : R) (t : Nat) :
    Track t (Nat.cast t * (a+b)) (pairs a b t) := by
  induction t with
  | zero =>
    rw [Semiring.natCast_zero,Semiring.zero_mul]
    exact Track.done 0
  | succ t ih =>
    rw [pairs,Semiring.natCast_succ]
    have eq : (Nat.cast t+1)*(a+b) = a+(b+Nat.cast t*(a+b)) := by grind
    rw [eq]
    exact Track.mixed a b ih

omit [LinearOrder R] [OrderedRing R] in
theorem sameSquares (a : R) (t : Nat) :
    (pairs a a t).map (fun z => z*z) = (pairs a (-a) t).map (fun z => z*z) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have eq : (-a)*(-a) = a*a := by grind
    simp only [pairs,List.map_cons,eq,ih]

omit [LinearOrder R] [OrderedRing R] in
theorem obstruction (a : R) (t : Nat) :
    let y := sum (pairs a a t) id
    y * y = Nat.cast (2*t) * sum (pairs a a t) (fun z => z*z) ∧
    sum (pairs a (-a) t) id = 0 := by
  intro y
  have eq : sum (pairs a a t) (fun z => z*z) = Nat.cast t*(a*a+a*a) := by
    induction t with
    | zero => simp only [pairs,sum,List.map_cons,List.foldr_cons,List.map_nil,List.foldr_nil,
        Semiring.natCast_zero,Semiring.zero_mul,Semiring.add_zero]
    | succ t ih =>
      change a*a+(a*a+sum (pairs a a t) (fun z => z*z)) = _
      rw [ih,Semiring.natCast_succ]
      grind
  dsimp only [y]
  rw [eq,reconstruct (mixedTrace a a t),reconstruct (mixedTrace a (-a) t),
      Semiring.natCast_mul,← Semiring.ofNat_eq_natCast 2]
  constructor <;> grind

-- Scores are in units of 2^-512. This is the numerator of the bound on 2P.
def numerator (h q risk : Nat) :=
  (2*h+1)*((2*q+1)*(3*risk + 96*q^2))

theorem atCap {q h H risk : Nat} (cap : q ≤ 2^106) (history : h ≤ H) :
    numerator h q risk ≤ numerator H (2^106) risk := by
  have sq := Nat.pow_le_pow_left cap 2
  unfold numerator
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))

def dyadic (H b : Nat) : Prop :=
  numerator H (2^106) (2^(512-b)) < 2^512 ∧
  2^512 ≤ numerator H (2^106) (2^(513-b))

theorem thresholds :
    dyadic 0 109 ∧ dyadic 1 111 ∧ dyadic (2^20) 130 ∧
    dyadic (2^40) 150 ∧ dyadic (2^64) 174 ∧ dyadic (2^80) 190 ∧
    dyadic (2^106) 216 := by
  unfold dyadic
  decide +kernel

theorem reservation {w r t h H bits : Nat}
    (budget : FullColumn.original w r t ≤ 2^128) (history : h ≤ H)
    (row : dyadic H bits) :
    numerator h (r+t) (2^(512-bits)) < 2^512 :=
  Nat.lt_of_le_of_lt (atCap (Row.timed budget) history) row.1

#print axioms mixedTrace
#print axioms sameSquares
#print axioms obstruction
#print axioms atCap
#print axioms thresholds
#print axioms reservation
#print axioms reconstruct
#print axioms select
#print axioms oneCoordinate
#print axioms byHistory
#print axioms aggregate
end
end LatticePost.Records
