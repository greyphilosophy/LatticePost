import BaselineInputs

/-! Compare in coefficient coordinates as well as the standard NTT
    representation. The public matrix has six rows and five columns.
    The systematic identity is tested at all 256 roots. -/
namespace LatticePost.Baseline
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open FullColumn

open Strong

def small1 (s : Secret) (c : Column) : Signed :=
  fun i => ((s (maskIndex c i)).val : Int) - 4
def small2 (e : ErrorVec) (row : Row) : Signed :=
  fun i => ((e (output row i)).val : Int) - 4

theorem matrixEntry (a : Matrix) (row : Row) (c : Column) (j : Index) :
    ntt a (entry row c j) = transform (block a row c) j :=
  congrFun (mapBlock transform a row c) j

theorem equation (a : Matrix) (s : Secret) (e : ErrorVec) (row : Row) (j : Index) :
    let y := Recovery.sampleRelation (ntt a) (join s e)
    spectrum (Recovery.full y row) j =
      dot (ntt a) row (reduce (pack (small1 s))) j + spectrum (small2 e row) j := by
  dsimp only [Recovery.sampleRelation]
  have x : (Recovery.secrets (join s e)).s1 = small1 s := funext fun c => funext (firstCoeff s e c)
  have y : (Recovery.secrets (join s e)).s2 = small2 e := funext fun r => funext (secondCoeff s e r)
  have canon (sk : Secrets) :
      Recovery.full (Recovery.flattenRelation (relation (ntt a) sk)) row =
        relation (ntt a) sk row := by
    funext i; rw [Recovery.fullFlat,relation,Int.emod_emod]
  rw [canon,publicSpec,x,y]

theorem zeroRow (a : Matrix) (z : Response) (u : Full) (row : Row) :
    (∀ i, (u row i + mat a z row i) % 8380417 = 0) ↔
    ∀ j, spectrum (u row) j + dot a row (reduce z) j = 0 := by
  let v := fun i => u row i + mat a z row i
  have eq (j : Index) : spectrum v j = spectrum (u row) j + dot a row (reduce z) j := by
    rw [← matSpec]; exact addSpec _ _ _
  constructor
  · intro zero j
    have same : liftPoly v = liftPoly (fun _ => 0) := by
      funext i; apply Fin.ext; simp only [liftPoly,v,residue,zero]; rfl
    rw [← eq,spectrum,same]
    exact zeroSpec _
  · intro zero i
    have same : liftPoly v = liftPoly (fun _ => 0) := by
      apply injective
      funext j
      exact (eq j).trans ((zero j).trans (zeroSpec j).symm)
    exact residueSame (congrFun same i)

theorem systematicIff (a : Matrix) (z : Response) (u : Full) :
    systematic (ntt a) strongRadius z u ↔
      (z ≠ (fun _ => 0) ∨ u ≠ (fun _ _ => 0)) ∧
      (∀ i, -1048184 ≤ z i ∧ z i ≤ 1048184) ∧
      (∀ row i, -1048184 ≤ u row i ∧ u row i ≤ 1048184) ∧
      ∀ row j, spectrum (u row) j + dot (ntt a) row (reduce z) j = 0 := by
  simp only [systematic,radii.2.1,Forgery.Bounded,zeroRow]

def mlwe (p : Decision b R) :=
  let f := fun a col => execute (p a col)
  let d := realInput f - randomInput f
  if 0 ≤ d then d else -d

def msis (p : MatrixPlayer b R) :=
  avg setups.xs fun a => beginRun (ntt a) (p (ntt a))

theorem mlweEq (p : Decision b R) : mlwe p = rate p := by
  simp only [mlwe,realEq,randomEq,rate,advantage]

theorem msisEq (p : MatrixPlayer b R) : msis p = matrixScore p :=
  matrixMean (fun a => beginRun a (p a))

theorem layout : 6*5*256 = 7680 ∧ 5*256 = 1280 ∧ 6*256 = 1536 ∧
    2*4+1 = 9 ∧ 2*1048184 < 8380417 := by decide +kernel

#print axioms matrixEntry
#print axioms equation
#print axioms zeroRow
#print axioms systematicIff
#print axioms mlweEq
#print axioms msisEq
#print axioms layout
end
end LatticePost.Baseline
