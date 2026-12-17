import Setup

/-!
A challenge is a sum of 49 signed monomials. Derive its coefficient bound
and its NTT action together. Then prove the public residual identity for
a key constructed from the two small secret vectors.
-/
namespace LatticePost.ClassicalGame
open PointMass Transform
open scoped Lean.Grind
noncomputable section

abbrev Signed := Index → Int
abbrev Term := Index × Bool
abbrev Challenge := {ts : List Term // ts.length = 49}
abbrev Expand := Seeds → Challenge

def liftPoly (x : Signed) : Poly := fun i => residue (x i)
def spectrum (x : Signed) := transform (liftPoly x)

theorem residueSub (x y : Int) : residue (x-y) = residue x - residue y := by
  apply Fin.ext
  simp only [residue, Fin.sub_def]
  omega

theorem residueAdd (x y : Int) : residue (x+y) = residue x + residue y := by
  apply Fin.ext
  simp only [residue, Fin.add_def]
  omega

private theorem residueNeg (x : Int) : residue (-x) = -residue x := by
  have h := residueSub 0 x
  rw [Int.zero_sub] at h
  rw [h, show residue 0 = 0 by rfl]
  grind -cutsat

theorem subSpec (x y : Signed) (j : Index) :
    spectrum (fun i => x i - y i) j = spectrum x j - spectrum y j := by
  have h : liftPoly (fun i => x i - y i) = fun i => liftPoly x i - liftPoly y i :=
    funext (fun i => residueSub _ _)
  unfold spectrum
  rw [h,transformSub]

theorem addSpec (x y : Signed) (j : Index) :
    spectrum (fun i => x i + y i) j = spectrum x j + spectrum y j := by
  let z : Signed := fun i => x i + y i
  have h := subSpec z y j
  have e : (fun i => z i - y i) = x := funext fun i => by unfold z; omega
  rw [e] at h
  change spectrum z j = _
  grind -cutsat

theorem zeroSpec (j : Index) : spectrum (fun _ => 0) j = 0 := by
  have h := subSpec (fun _ => 0) (fun _ => 0) j
  simp only [Int.sub_self] at h
  grind -cutsat

theorem negSpec (x : Signed) (j : Index) :
    spectrum (fun i => -x i) j = -spectrum x j := by
  have h := subSpec (fun _ => 0) x j
  simp only [Int.zero_sub,zeroSpec] at h
  rw [h]
  grind -cutsat

private theorem evalLast (xs : List F) (v t : F) :
    eval (xs ++ [v]) t = eval xs t + (t^xs.length)*v := by
  induction xs with
  | nil => simp only [List.nil_append,eval,List.length_nil]; change v+t*0 = 0+1*v; grind -cutsat
  | cons x xs ih =>
    have step (n : Nat) : t^(n+1) = t^n*t := rfl
    simp only [List.cons_append,eval,ih,List.length_cons,step]
    grind -cutsat

/-- Multiplication by X modulo X^256+1. -/
def turn (x : Signed) : Signed :=
  fun i => Fin.cases (-x (Fin.last 255)) (fun k : Fin 255 => x k.castSucc) i

private theorem lastList {n : Nat} (f : Fin (n+1) → F) :
    List.ofFn f = List.ofFn (fun i : Fin n => f i.castSucc) ++ [f (Fin.last n)] := by
  rw [List.ofFn_add]
  congr 1

private theorem turnList (x : Signed) :
    List.ofFn (liftPoly (turn x)) =
    -liftPoly x (Fin.last 255) :: List.ofFn (fun i : Fin 255 => liftPoly x i.castSucc) := by
  rw [List.ofFn_succ]
  change residue (-x (Fin.last 255)) :: _ = _
  rw [residueNeg]
  rfl

private theorem turnEval (t u v : F) (rootEq : t^256 = -1) :
    -v + t*u = t*(u + t^255*v) := by
  have step : t^255*t = -1 := rootEq
  have e : t*(u + t^255*v) = t*u + (t^255*t)*v := by grind -cutsat
  rw [e,step]
  grind -cutsat

theorem turnSpec (x : Signed) (j : Index) : spectrum (turn x) j = root j * spectrum x j := by
  unfold spectrum transform
  rw [turnList,eval,lastList (liftPoly x),evalLast,List.length_ofFn]
  exact turnEval _ _ _ (rootPower j)

def roll (x : Signed) : Nat → Signed
  | 0 => x
  | n+1 => turn (roll x n)

theorem rollSpec (x : Signed) (n : Nat) (j : Index) :
    spectrum (roll x n) j = (root j)^n * spectrum x j := by
  induction n with
  | zero => change spectrum x j = 1*spectrum x j; grind -cutsat
  | succ n ih =>
    have step : (root j)^(n+1) = (root j)^n * root j := rfl
    rw [roll,turnSpec,ih,step]
    grind -cutsat


def action (x : Signed) : List Term → Signed
  | [] => fun _ => 0
  | e::cs => fun i =>
    if e.2 then action x cs i - roll x e.1.val i else action x cs i + roll x e.1.val i

def factor (j : Index) : List Term → F
  | [] => 0
  | e::cs => if e.2 then factor j cs - root j ^ e.1.val else factor j cs + root j ^ e.1.val

theorem actionSpec (x : Signed) (ts : List Term) (j : Index) :
    spectrum (action x ts) j = factor j ts * spectrum x j := by
  induction ts with
  | nil => rw [action,zeroSpec,factor]; grind -cutsat
  | cons e cs ih =>
    cases e with
    | mk k sign =>
      cases sign
      · change spectrum (fun i => action x cs i + roll x k.val i) j =
          (factor j cs + root j^k.val)*spectrum x j
        rw [addSpec,ih,rollSpec]
        grind -cutsat
      · change spectrum (fun i => action x cs i - roll x k.val i) j =
          (factor j cs - root j^k.val)*spectrum x j
        rw [subSpec,ih,rollSpec]
        grind -cutsat

def Small (x : Signed) := ∀ i, -4 ≤ x i ∧ x i ≤ 4

private theorem rollSmall (x : Signed) (h : Small x) (n : Nat) : Small (roll x n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro i
    cases i using Fin.cases with
    | zero =>
      have := ih (Fin.last 255)
      change -4 ≤ -roll x n (Fin.last 255) ∧ -roll x n (Fin.last 255) ≤ 4
      omega
    | succ k => exact ih k.castSucc

theorem actionSmall (x : Signed) (hx : Small x) (c : Challenge) (i : Index) :
    -196 ≤ action x c.val i ∧ action x c.val i ≤ 196 := by
  have aux (ts : List Term) :
      -4 * (ts.length : Int) ≤ action x ts i ∧ action x ts i ≤ 4 * (ts.length : Int) := by
    induction ts with
    | nil => simp [action]
    | cons e ts ih =>
      have := rollSmall x hx e.1.val i
      simp only [List.length_cons,action]
      split <;> omega
  have h := aux c.val
  rw [c.property] at h
  exact h

structure Secrets where
  s1 : Column → Signed
  s2 : Row → Signed
  first : ∀ c, Small (s1 c)
  second : ∀ r, Small (s2 r)

abbrev Full := Row → Signed
abbrev Vector := Vec 1280

def unpack (x : Vector) (c : Column) : Signed := fun i => x (maskIndex c i)
def pack (x : Column → Signed) : Vector :=
  fun i => x ⟨i.val / 256,by omega⟩ ⟨i.val % 256,by omega⟩
def reduce (x : Vector) : Mask 8380417 := fun i => residue (x i)

theorem unpackPack (x : Column → Signed) (c : Column) : unpack (pack x) c = x c := by
  funext i
  have e : (⟨(maskIndex c i).val/256,by omega⟩ : Column) = c :=
    Fin.ext (by simp only [maskIndex]; omega)
  have f : (⟨(maskIndex c i).val%256,by omega⟩ : Index) = i :=
    Fin.ext (by simp only [maskIndex]; omega)
  unfold unpack pack
  rw [e,f]

theorem reducedPoly (x : Vector) (c : Column) :
    maskPoly (reduce x) c = liftPoly (unpack x c) := by
  funext i
  apply Fin.ext
  exact Nat.mod_eq_of_lt (residue (x (maskIndex c i))).isLt

def mat (a : Matrix) (x : Vector) (r : Row) : Signed :=
  fun i => (coeffs a r (reduce x) i).val

theorem matSpec (a : Matrix) (x : Vector) (r : Row) :
    spectrum (mat a x r) = dot a r (reduce x) := by
  have e : liftPoly (mat a x r) = coeffs a r (reduce x) := by
    funext i
    apply Fin.ext
    simp only [liftPoly,mat,residue]
    omega
  unfold spectrum
  rw [e,coeffs,forwardInverse]

def relation (a : Matrix) (sk : Secrets) : Full :=
  fun r i => (mat a (pack sk.s1) r i + sk.s2 r i) % 8380417

private theorem modSpec (x : Signed) :
    spectrum (fun i => x i % 8380417) = spectrum x := by
  apply congrArg transform
  funext i
  simp only [liftPoly,residue,Int.emod_emod]

theorem publicSpec (a : Matrix) (sk : Secrets) (r : Row) (j : Index) :
    spectrum (relation a sk r) j =
      dot a r (reduce (pack sk.s1)) j + spectrum (sk.s2 r) j := by
  have e := modSpec (fun i => mat a (pack sk.s1) r i + sk.s2 r i)
  exact (congrFun e j).trans ((addSpec _ _ j).trans
    (congrArg (· + spectrum (sk.s2 r) j) (congrFun (matSpec a (pack sk.s1) r) j)))

def delta (sk : Secrets) (c : Challenge) : Vector :=
  pack (fun col => action (sk.s1 col) c.val)

def displacement (sk : Secrets) (f : Expand) (v : Seeds) (i : Fin 1280) : Shift 196 :=
  ⟨delta sk (f v) i, actionSmall _ (sk.first _) _ _⟩

def respond (y : Vector) (sk : Secrets) (c : Challenge) : Vector :=
  fun i => y i + delta sk c i

theorem moved (a : Matrix) (sk : Secrets) (y : Vector) (c : Challenge) (r : Row) (j : Index) :
    spectrum (mat a (respond y sk c) r) j - spectrum (mat a y r) j =
      factor j c.val * dot a r (reduce (pack sk.s1)) j := by
  have sub (col : Column) :
      maskPoly (reduce (delta sk c)) col = fun i =>
        maskPoly (reduce (respond y sk c)) col i - maskPoly (reduce y) col i := by
    simp only [reducedPoly]
    funext i
    rw [show liftPoly (unpack (respond y sk c) col) i =
      liftPoly (unpack y col) i + liftPoly (unpack (delta sk c) col) i from residueAdd _ _]
    grind -cutsat
  rw [matSpec,matSpec, ← congrFun (dotSub a r _ _ _ sub) j]
  apply dotScale
  intro col
  unfold sample
  rw [reducedPoly,reducedPoly,delta,unpackPack,unpackPack]
  exact actionSpec _ _ _


def residual (a : Matrix) (u : Full) (x : Vector) (c : Challenge) : Full :=
  fun r i => (mat a x r i - action (u r) c.val i) % 8380417

theorem residueSame {x y : Int} (e : residue x = residue y) :
    x % 8380417 = y % 8380417 := by
  have h := congrArg Fin.val e
  simp only [residue] at h
  omega

/-- The simulator uses the full relation t. The real check uses s₂ and y.
    Their residuals agree for every seed, even on a rejected attempt. -/
theorem residualEq (a : Matrix) (sk : Secrets) (y : Vector) (c : Challenge) :
    residual a sk.s2 y c = residual a (relation a sk) (respond y sk c) c := by
  funext r
  let lhs : Signed := fun i => mat a y r i - action (sk.s2 r) c.val i
  let rhs : Signed := fun i => mat a (respond y sk c) r i - action (relation a sk r) c.val i
  have e : spectrum lhs = spectrum rhs := by
    funext j
    unfold lhs rhs
    rw [subSpec,subSpec,actionSpec,actionSpec,publicSpec]
    have shift := moved a sk y c r j
    grind -cutsat
  have eq : liftPoly lhs = liftPoly rhs := injective e
  funext i
  exact residueSame (congrFun eq i)

#print axioms actionSmall
#print axioms actionSpec
#print axioms residualEq

end
end LatticePost.ClassicalGame
