/-! Small mathematical vocabulary for the source-derived expressions.
    Signed intermediates live in Int. The range obligations are separate.
    Unsigned arithmetic wraps at the specified width. -/
namespace LatticePost.Reference.CValue

def u32 (x : Int) := (x % 4294967296).toNat
def narrow (x : Nat) := x % 4294967296
def add32 (x y : Nat) := (x+y) % 4294967296
def sub32 (x y : Nat) := (x+4294967296-y) % 4294967296
def mul32 (x y : Nat) := (x*y) % 4294967296
def mul64 (x y : Nat) := (x*y) % 18446744073709551616
def flag (b : Bool) : Int := if b then 1 else 0

theorem subExact {x y : Nat} (fits : x < 4294967296) (le : y ≤ x) :
    sub32 x y = x-y := by unfold sub32; omega

theorem castExact {x : Int} (fits : 0 ≤ x ∧ x < 4294967296) :
    (u32 x : Int) = x := by unfold u32; omega

#print axioms subExact
#print axioms castExact
end LatticePost.Reference.CValue
