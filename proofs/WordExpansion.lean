import IdealFork

/-! Construct the ideal expansion explicitly. A word of length 256 and
    weight 49 produces one signed monomial per nonzero coefficient.
    Equality of its polynomial images is exactly word equality. -/
namespace LatticePost.Fork
open ClassicalGame PointMass ClassicalStep
open Classical
noncomputable section
open Transform Bounds Forgery
set_option exponentiation.threshold 30000

namespace Ideal

private theorem basis (j : Nat) (hj : j < 256) (i : Index) :
    roll unitPoly j i = if i.val = j then 1 else 0 := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    cases i using Fin.cases with
    | zero =>
      change -roll unitPoly j (Fin.last 255) = if 0 = j+1 then 1 else 0
      rw [ih (by omega)]
      simp only [Fin.val_last]
      split <;> split <;> omega
    | succ k =>
      change roll unitPoly j k.castSucc = if k.val+1 = j+1 then 1 else 0
      rw [ih (by omega)]
      simp

def terms (j : Nat) : Word → List Term
  | [] => []
  | none::xs => terms (j+1) xs
  | some s::xs => (⟨j%256,by omega⟩,s) :: terms (j+1) xs

theorem termsLength (j : Nat) (w : Word) : (terms j w).length = weight w := by
  induction w generalizing j with
  | nil => rfl
  | cons v xs ih => cases v <;> simp [terms,weight,ih]

def encodeWord (w : Output) : Challenge :=
  ⟨terms 0 w.val, (termsLength _ _).trans ((member _ _ _).mp w.property).2⟩

private def sign : Option Bool → Int
  | none => 0
  | some false => 1
  | some true => -1

private def value : Word → Nat → Int
  | [], _ => 0
  | v::_, 0 => sign v
  | _::xs, j+1 => value xs j

private theorem coefficient (j : Nat) (w : Word) (size : j+w.length ≤ 256) (i : Index) :
    action unitPoly (terms j w) i = if i.val < j then 0 else value w (i.val-j) := by
  induction w generalizing j with
  | nil => simp [terms,action,value]
  | cons v xs ih =>
    rw [List.length_cons] at size
    have a := ih (j+1) (by omega)
    have e : j%256 = j := Nat.mod_eq_of_lt (by omega)
    have r := basis j (by omega) i
    have b : value (v::xs) (i.val-j) =
        if i.val ≤ j then sign v else value xs (i.val-(j+1)) := by
      split
      · rw [show i.val-j = 0 by omega,value]
      · rw [show i.val-j = (i.val-(j+1))+1 by omega,value]
    rw [b]
    cases v with
    | none => simp only [terms,a,sign]; split <;> split <;> (try split) <;> omega
    | some s =>
      cases s <;> simp only [terms,action,e,r,a,sign,Bool.false_eq_true,if_false,if_true] <;>
        split <;> split <;> split <;> (try split) <;> omega

private theorem unique (x y : Word) (size : x.length = y.length)
    (same : ∀ j, j < x.length → value x j = value y j) : x = y := by
  induction x generalizing y with
  | nil => exact (List.eq_nil_of_length_eq_zero size.symm).symm
  | cons a xs ih =>
    cases y with
    | nil => contradiction
    | cons b ys =>
      rw [List.length_cons,List.length_cons] at size
      have first : sign a = sign b := same 0 (by simp)
      have inj : ∀ u v : Option Bool, sign u = sign v → u = v := by
        rintro (_|(_|_)) (_|(_|_)) <;> decide +kernel
      have tails := ih ys (Nat.succ.inj size) (fun j hj => same (j+1) (by simp [hj]))
      rw [inj a b first,tails]

theorem faithful (f : Map49) (u v : Seeds) :
    imageOf (fun x => encodeWord (f x)) u = imageOf (fun x => encodeWord (f x)) v ↔
      f u = f v := by
  constructor
  · intro eq
    have su := ((member _ _ _).mp (f u).property).1
    have sv := ((member _ _ _).mp (f v).property).1
    apply Subtype.ext
    apply unique _ _ (su.trans sv.symm)
    intro j hj
    let i : Index := ⟨j,by omega⟩
    have e := congrFun eq i
    change action unitPoly (terms 0 (f u).val) i = action unitPoly (terms 0 (f v).val) i at e
    rw [coefficient _ _ (by omega),coefficient _ _ (by omega)] at e
    simpa only [i,Nat.not_lt_zero,if_false,Nat.sub_zero] using e
  · intro e
    simp only [imageOf,e]

/-- Instantiate the ideal family for arbitrary strategies and auxiliary
    functions. The public map may be known to the strategy. -/
def canonical {qH qS : Nat} (base : Map49 → Game qH qS) : Family qH qS where
  game f := { base f with challenge := fun u => encodeWord (f u) }
  faithful := faithful

theorem mapsExist : ∃ n, 0 < n ∧ Nonempty (Space Map49 n) := by
  have pos : 0 < outputs.xs.length := by
    rw [outputs.size]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (choosePositive _ _ (by decide))
  obtain ⟨y,_⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  exact tablesExist seeds outputs y

theorem canonicalMass {n qH qS : Nat} (fs : Space Map49 n) (base : Map49 → Game qH qS) :
    D*R*total (fs.xs.map (canonical base).game) (fun g => bucket g.challenge) ≤ n*M*(R+1) :=
  familyPeak fs (canonical base)

#print axioms termsLength
#print axioms faithful
#print axioms mapsExist
#print axioms canonicalMass

end Ideal

end
end LatticePost.Fork
