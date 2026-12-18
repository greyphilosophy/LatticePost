import SparseChallenge
import InverseNTT

/-! From distinct positional writes to the multiplier used in the
    signing identity. No independence of challenge coefficients is assumed. -/
namespace LatticePost.Reference.Ball
open Transform
open ClassicalGame (Term)
open scoped Lean.Grind

def oneAt (i : Index) : Poly := fun k => if i = k then 1 else 0

private theorem zeros (n : Nat) (x : F) :
    eval (List.ofFn fun _ : Fin n => (0 : F)) x = 0 := by
  induction n with
  | zero => rw [List.ofFn_zero,eval]
  | succ n ih =>
    rw [List.ofFn_succ,eval,ih]
    grind -cutsat

private theorem unitEval {n : Nat} (i : Nat) (hi : i < n) (x : F) :
    eval (List.ofFn fun k : Fin n => if i = k.val then (1 : F) else 0) x = x^i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [List.ofFn_succ,eval]
    cases i with
    | zero =>
      simp only [Fin.val_zero,Fin.val_succ,Nat.zero_ne_add_one,if_false,if_true,zeros]
      change 1 + x * 0 = 1
      grind -cutsat
    | succ i =>
      simp only [Fin.val_zero,Fin.val_succ,Nat.succ_ne_zero,if_false,Nat.succ.injEq]
      rw [ih i (by omega),show x^(i+1) = x^i * x by rfl]
      grind -cutsat

theorem unitTransform (i j : Index) : transform (oneAt i) j = (root j)^i.val := by
  unfold transform oneAt
  simp only [Fin.ext_iff]
  have eq := unitEval (n := 256) i.val i.isLt (root j)
  exact congrArg Fin.val eq

theorem emptyAt {k : Index} {xs : List Term} (missing : k ∉ xs.map Prod.fst) :
    coeff xs k = 0 := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at missing
    rw [coeff, if_neg (Ne.symm missing.1),ih missing.2]

theorem plus (p q : Poly) (j : Index) :
    transform (fun i => p i + q i) j = transform p j + transform q j := by
  let z : Poly := fun i => p i + q i
  have h := transformSub z q j
  have e : (fun i => z i - q i) = p := by funext i; unfold z; grind -cutsat
  rw [e] at h
  change transform z j = _
  grind -cutsat

theorem transformEq (xs : List Term) (nd : (xs.map Prod.fst).Nodup) (j : Index) :
    transform (coeff xs) j = ClassicalGame.factor j xs := by
  induction xs with
  | nil => exact zeros 256 _
  | cons e xs ih =>
    obtain ⟨missing,rest⟩ := List.nodup_cons.mp nd
    have zero := emptyAt missing
    rw [ClassicalGame.factor]
    split
    · rename_i h
      have sub : coeff (e::xs) = (fun k => coeff xs k - oneAt e.1 k) := by
        funext k
        by_cases eq : e.1 = k
        · subst k; simp only [coeff,oneAt,value,if_true,h,zero]; grind -cutsat
        · simp only [coeff,oneAt,if_neg eq]; grind -cutsat
      rw [sub,transformSub,ih rest,unitTransform]
    · rename_i h
      have add : coeff (e::xs) = (fun k => coeff xs k + oneAt e.1 k) := by
        funext k
        by_cases eq : e.1 = k
        · subst k; simp only [coeff,oneAt,value,if_true,if_neg h,zero]; grind -cutsat
        · simp only [coeff,oneAt,if_neg eq]; grind -cutsat
      rw [add,plus,ih rest,unitTransform]

theorem productEq (xs : List Term) (nd : (xs.map Prod.fst).Nodup) (x : ClassicalGame.Signed) :
    NTT.pointwise (NTT.ntt (ClassicalGame.liftPoly x)) (NTT.ntt (coeff xs)) =
      ClassicalGame.liftPoly (ClassicalGame.action x xs) := by
  rw [NTT.forwardEq (coeff xs),funext (transformEq xs nd),NTT.product]

theorem finiteProduct44 (s : Sign44.Signs) (x : Sign44.Chunk) (c : Sign44.Challenge)
    (ok : Sign44.expand s x = some c) (p : ClassicalGame.Signed) :
    NTT.pointwise (NTT.ntt (ClassicalGame.liftPoly p))
      (NTT.ntt ((List.ofFn x).foldl (step 39 217 (Sign44.sign s)) (view [])).2) =
    ClassicalGame.liftPoly (ClassicalGame.action p c.val) := by
  obtain ⟨nd,eq⟩ := challenge44 s x c ok
  rw [← eq]
  exact productEq c.val nd p

theorem finiteProduct65 (s : Stream.Tape) (k : Nat) (p : ClassicalGame.Signed) :
    NTT.pointwise (NTT.ntt (ClassicalGame.liftPoly p))
      (NTT.ntt ((Stream.indices s k).foldl (step 49 207 (Stream.sign s)) (view [])).2) =
    ClassicalGame.liftPoly (ClassicalGame.action p (Stream.sample s k)) := by
  obtain ⟨nd,eq⟩ := challenge65 s k
  rw [← eq]
  exact productEq _ nd p

#print axioms transformEq
#print axioms productEq
#print axioms finiteProduct44
#print axioms finiteProduct65
end LatticePost.Reference.Ball
