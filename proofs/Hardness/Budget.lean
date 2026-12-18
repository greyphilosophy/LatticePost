import Std

/-! A cost implication, independent of any soundness assumption. The predicate
    parameters stand for sets of possible prices. Supplying the transformation
    between certificates is a separate obligation for each proof format. -/
namespace LatticePost.Cost
def Excludes (claimed : Nat → Prop) (limit : Nat) :=
  ∀ price ≤ limit, ¬ claimed price

theorem transfer {A B : Nat → Prop} {overhead limit : Nat}
    (ok : overhead ≤ limit)
    (wrap : ∀ m, A m → ∃ n ≤ m+overhead, B n)
    (lower : Excludes B limit) : Excludes A (limit-overhead) := by
  intro m le valid
  obtain ⟨n,h,p⟩ := wrap m valid
  exact lower n (by omega) p

theorem necessary {contradiction hardness : Nat → Prop}
    (wrap : ∀ m, contradiction m → ∃ n ≤ m+8, hardness n)
    (lower : Excludes hardness (2^128)) :
    Excludes contradiction (340282366920938463463374607431768211448) :=
  transfer (limit := 2^128) (overhead := 8) (by decide +kernel) wrap lower

-- The wrapper costs five units once the endpoint proof is in scope.
-- The separate replay driver measures the auxiliary declarations.
theorem endpoint {edge hardness : Nat → Prop} (cost : Nat) (ok : cost+5 ≤ 2^128)
    (wrap : ∀ m, edge m → ∃ n ≤ m+(cost+5), hardness n)
    (lower : Excludes hardness (2^128)) :
    Excludes edge (2^128 - (cost+5)) :=
  transfer ok wrap lower

#print axioms endpoint
#print axioms transfer
#print axioms necessary
end LatticePost.Cost
