import SetupRead
import StreamBuffers

/-! Exact conditional uniformity on successful setup. The output
    alphabet has no multiplicities, each input in a Space occurs once.
    Ratios are expressed by cross multiplication, even at zero mass. -/
namespace LatticePost.Reference.Setup
open PointMass Stream Seeded ClassicalGame Classical
noncomputable section
variable {w q n p a b : Nat} {A B : Type}

theorem exchange (inputs : Space A a) (outputs : Space B b)
    (swap : A × B → A × B) (twice : ∀ z, swap (swap z) = z)
    (f : A × B → Nat) :
    (total inputs.xs fun t => total outputs.xs fun y => f (swap (t,y))) =
    total inputs.xs fun t => total outputs.xs fun y => f (t,y) := by
  have eq := sameSpace (relabel (product inputs outputs) swap swap twice twice)
    (product inputs outputs) f
  change total ((product inputs outputs).xs.map swap) f = _ at eq
  rw [sumMap,prodSum,prodSum] at eq
  exact eq

theorem pattern (c : Codec w q) (x : Tuple n w) (y : Tuple 256 q) :
    enough c 256 (swapDigits c x y).1 ↔ enough c 256 x := by
  have h := congrArg (List.countP id) (c.pattern (asList x).val (asList y).val)
  simp only [List.countP_map,Function.comp_def,id] at h
  simp only [enough,swapDigits,listTuple,Codec.perm,List.length_filterMap_eq_countP,h]

theorem unchanged (c : Codec w q) (t : Batch p n w) (y : Tuple (256*p) q) :
    full c (patch c t y) ↔ full c t := by simp only [full,patch,pattern]

def indicator (P : Prop) := if P then 1 else 0

def value (c : Codec w q) (pad : Tuple (256*p) q) (t : Batch p n w)
    (f : Tuple (256*p) q → Nat) := ((load c t pad).map f).getD 0

theorem contribution (c : Codec w q) (pad y : Tuple (256*p) q) (t : Batch p n w)
    (f : Tuple (256*p) q → Nat) :
    value c pad (patch c t y) f = indicator (full c t) * f y := by
  rw [value,padding _ _ _ (complete c t y)]
  simp only [load,(twiceBatch c t y).2,unchanged,indicator]
  split <;> simp

theorem conditional (c : Codec w q) (pad : Tuple (256*p) q)
    (inputs : Space (Batch p n w) a) (outputs : Space (Tuple (256*p) q) b)
    (f : Tuple (256*p) q → Nat) :
    total inputs.xs (fun t => value c pad t f) * b =
      total inputs.xs (fun t => indicator (full c t)) * total outputs.xs f := by
  have h := exchange inputs outputs
    (fun z => (patch c z.1 z.2,complete c z.1 z.2))
    (fun z => Prod.ext (twiceBatch c z.1 z.2).1 (twiceBatch c z.1 z.2).2)
    (fun z => value c pad z.1 f)
  simp only [contribution,← scaleL,← PointMass.scale,constant,Space.size] at h
  rw [Nat.mul_comm]
  exact h.symm

#print axioms unchanged
#print axioms conditional
end
end LatticePost.Reference.Setup
