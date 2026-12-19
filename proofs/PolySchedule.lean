import PolyRoots

/-! The outer length and root cursor, block order, and both addresses
    of each pair. A rank counts pairs, not individual array stores. -/
namespace LatticePost.Reference.CSource.Polynomial
open Transform

def plan (back : Bool) : Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | n+1, w, m => (w,m) :: plan back n
      (if back then w <<< 1 else w >>> 1)
      (if back then m - 128 / w else m + 128 / w)

def cursor (back : Bool) (w : Nat) := if back then 256/w else 128/w-1
def stages (back : Bool) := if back then NTT.stages.reverse else NTT.stages
def loop (back : Bool) := if back then plan true 8 1 256 else plan false 8 128 0

theorem planEq (back : Bool) :
    loop back = (stages back).map (fun w => (w,cursor back w)) := by
  cases back <;> decide +kernel

def grid (rows w : Nat) := (List.range rows).flatMap fun r =>
  (List.range w).map fun j => w*r+j

theorem gridEq (rows w : Nat) : grid rows w = List.range (w*rows) := by
  induction rows with
  | zero => simp [grid]
  | succ r ih =>
    rw [grid,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      ← grid,ih,Nat.mul_succ,List.range_add]

def pos (w k : Nat) := 2*w*(k/w) + k%w
def rank (w i : Nat) := w*NTT.group w i + i%w
def slot (back : Bool) (w m k : Nat) := if back then m-1-k/w else m+1+k/w

set_option maxRecDepth 4096
set_option maxHeartbeats 2300000

theorem geometry : ∀ d : Fin 8, ∀ i : Index,
    let w := 2^d.val
    rank w i.val < 128 ∧ pos w (rank w i.val) = NTT.left w i.val ∧
    rank w i.val / w = NTT.group w i.val := by decide +kernel

theorem addresses : ∀ d : Fin 8, ∀ k : Fin 128,
    let w := 2^d.val
    pos w k.val + w < 256 ∧ rank w (pos w k.val) = k.val ∧
    rank w (pos w k.val+w) = k.val ∧
    slot false w (cursor false w) k.val < 256 ∧
    slot true w (cursor true w) k.val < 256 := by decide +kernel

theorem blocks : ∀ d : Fin 8, let w := 2^d.val
    0 < w ∧ w * (128 / w) = 128 ∧ 2*w*(128/w) = 256 ∧
    cursor false w + 1 = 128/w := by decide +kernel

theorem order {w : Nat} (good : w ∈ NTT.stages) :
    grid (128/w) w = List.range 128 := by
  obtain ⟨d,rfl⟩ := NTT.valid good
  rw [gridEq,(blocks d).2.1]

theorem blockIndex : ∀ d : Fin 8, ∀ k : Fin 128, let w := 2^d.val
    k.val / w < 128 / w ∧ k.val % w < w ∧
    w*(k.val / w) + k.val % w = k.val := by decide +kernel

#print axioms planEq
#print axioms order
#print axioms geometry
#print axioms addresses
end LatticePost.Reference.CSource.Polynomial
