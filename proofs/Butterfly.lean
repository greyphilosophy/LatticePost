import Interpolation

/-! Reference NTT loop indices. Each stage pairs the two halves of every
    block of size 2*w. The forward table cursor increases from 128/w,
    the inverse cursor decreases from 256/w - 1. -/
namespace LatticePost.Reference.NTT
open Transform
open scoped Lean.Grind
abbrev Buffer := Nat → F
def stages := [128,64,32,16,8,4,2,1]

def group (w i : Nat) := i / w / 2
def base (w i : Nat) := w * (i / w)
def left (w i : Nat) := (w+w) * group w i + i % w
def firstHalf (w i : Nat) := i / w % 2 = 0
instance (w i : Nat) : Decidable (firstHalf w i) := inferInstanceAs (Decidable (i / w % 2 = 0))

def table (i : Nat) := (1753 : F)^rev 8 i
def twiddle (w i : Nat) := table (128 / w + group w i)
def factor (w i : Nat) := if firstHalf w i then twiddle w i else -twiddle w i
def reciprocal (w i : Nat) := -table (256 / w - 1 - group w i)

def forward (w : Nat) (p : Buffer) (i : Nat) :=
  let l := left w i
  p l + factor w i * p (l+w)
def backward (w : Nat) (p : Buffer) (i : Nat) :=
  let l := left w i
  if firstHalf w i then p l + p (l+w) else (p l - p (l+w)) * reciprocal w i

/-- The table assignment at bit-reversed i stores the i-th power. -/
theorem tableEq (i : Index) : table (rev 8 i.val) = (1753 : F)^i.val := by
  unfold table; rw [(rev_ok i).2]

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def layout (w i : Nat) : Prop :=
  let l := left w i
  l + w < 256 ∧ (if firstHalf w i then l else l+w) = i ∧
  left w l = l ∧ left w (l+w) = l ∧
  factor w l = twiddle w i ∧ factor w (l+w) = -twiddle w i ∧
  twiddle w i * reciprocal w i = 1
instance (w i : Nat) : Decidable (layout w i) := by unfold layout; dsimp only; infer_instance

theorem stageShape :
    ∀ d : Fin 8, ∀ j : Index, layout (2^d.val) j.val := by decide +kernel

theorem stagePower :
    ∀ d : Fin 8, ∀ j : Index, factor (2^d.val) j.val = (root j)^(2^d.val) := by decide +kernel

theorem valid {w : Nat} (h : w ∈ stages) : ∃ d : Fin 8, 2^d.val = w := by
  rw [show stages = (List.finRange 8).reverse.map (fun d => 2^d.val) by decide +kernel] at h
  obtain ⟨d,_,e⟩ := List.mem_map.mp h
  exact ⟨d,e⟩

#print axioms tableEq
#print axioms stageShape
#print axioms stagePower
end LatticePost.Reference.NTT
