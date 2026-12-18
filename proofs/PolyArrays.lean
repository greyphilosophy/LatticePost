import PolyProducts

/-! Eager buffers for the differential tests. The interpreter can
    recompute an entire transform each time a function is indexed.
    Store its array once and prove equality at every index. -/
namespace LatticePost.Reference.CSource.Polynomial.Arrays
open Transform

def view (a : Array Nat) : Words := fun j => read a j.val
def scaledView (a : Array Nat) : Words := fun j => scale (read a j.val)

def forward (x : Words) := execute false (Array.ofFn x)
def inverse (x : Words) := execute true (Array.ofFn x)
def product (x y : Words) := inverse fun j => point (x j) (y j)
def dot {n : Nat} (x y : Fin n → Words) := inverse fun j =>
  (List.ofFn (id : Fin n → Fin n)).foldl (fun s c => accumulate s (x c j) (y c j)) 0

theorem forwardEq (x : Words) : view (forward x) = Polynomial.forward x := rfl
theorem inverseEq (x : Words) : scaledView (inverse x) = Polynomial.inverse x := rfl
theorem productEq (x y : Words) : scaledView (product x y) = Polynomial.product x y := rfl
theorem dotEq {n : Nat} (x y : Fin n → Words) : scaledView (dot x y) = Polynomial.dot x y := rfl

#print axioms forwardEq
#print axioms inverseEq
#print axioms productEq
#print axioms dotEq
end LatticePost.Reference.CSource.Polynomial.Arrays
