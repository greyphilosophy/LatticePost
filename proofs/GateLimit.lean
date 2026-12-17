import Counts

/-!
Upper bound for one additive proposal with a common accepted subdistribution
for every shift in a box. We use counts with a common denominator. The
proposal may correlate coordinates and the accepted counts may be nonuniform.
See docs/rejection-limit.md for scope and the argument for structured shifts.
-/
namespace LatticePost.GateLimit
open LatticePost.PointMass

private theorem localMono (xs : List Nat) (f g : Nat → Nat)
    (h : ∀ i ∈ xs, f i ≤ g i) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    exact Nat.add_le_add (h a (by simp)) (ih (fun i mem => h i (by simp [mem])))

private theorem sumHead (k : Nat) (f : Nat → Nat) :
    total (List.range (k+1)) f =
      f 0 + total (List.range k) (fun i => f (i+1)) := by
  rw [List.range_succ_eq_map, total, sumMap]

/-- Repeat the chosen output i for b extra proposals, in order. -/
private theorem repeatAt (w b : Nat) (p q : Nat → Nat)
    (dom : ∀ i, i < w → ∀ j, i ≤ j → j ≤ i + b → p i ≤ q j)
    (i : Nat) (hi : i < w) :
    total (List.range w) p + p i * b ≤ total (List.range (w+b)) q := by
  induction w generalizing p q i with
  | zero => omega
  | succ w ih =>
    cases i with
    | zero =>
      have first := localMono (List.range b) (fun _ => p 0) q (by
        intro j hj
        have := List.mem_range.mp hj
        exact dom 0 (by omega) j (by omega) (by omega))
      rw [constant, List.length_range, Nat.mul_comm] at first
      have last := localMono (List.range (w+1)) p (fun j => q (b+j)) (by
        intro j hj
        exact dom j (List.mem_range.mp hj) (b+j) (by omega) (by omega))
      rw [Nat.add_comm (w+1) b, List.range_add (n := b) (m := w+1), sumAppend, sumMap]
      omega
    | succ i =>
      have step := ih (fun k => p (k+1)) (fun k => q (k+1))
        (fun k hk l kl hl => dom (k+1) (by omega) (l+1) (by omega) (by omega))
        i (by omega)
      dsimp only at step
      rw [sumHead, show w+1+b = w+b+1 by omega, sumHead]
      have := dom 0 (by omega) 0 (by omega) (by omega)
      omega

/-- Sum the preceding inequality over every choice of repeated position. -/
theorem oneCoordinate (w b : Nat) (p q : Nat → Nat)
    (dom : ∀ i, i < w → ∀ j, i ≤ j → j ≤ i + b → p i ≤ q j) :
    total (List.range w) p * (w+b) ≤ total (List.range (w+b)) q * w := by
  have h := localMono (List.range w) (fun i => total (List.range w) p + p i * b)
    (fun _ => total (List.range (w+b)) q)
    (fun i hi => repeatAt w b p q dom i (List.mem_range.mp hi))
  rw [plus, constant, ← scale, constant, List.length_range] at h
  simpa only [Nat.mul_add, Nat.mul_comm w] using h

/-- Sum over n coordinates, each in [0,w). -/
def mass (w : Nat) : Nat → (List Nat → Nat) → Nat
  | 0, f => f []
  | n+1, f => total (List.range w) (fun i => mass w n (fun xs => f (i :: xs)))

/-- In offset coordinates a proposal j can produce output i exactly when
    i ≤ j ≤ i+b, where b is twice the shift radius. For every combination
    of such pairs, the proposal count must dominate the common accepted count. -/
def covers (w b : Nat) : Nat → (List Nat → Nat) → (List Nat → Nat) → Prop
  | 0, p, q => p [] ≤ q []
  | n+1, p, q => ∀ i, i < w → ∀ j, i ≤ j → j ≤ i+b →
      covers w b n (fun xs => p (i :: xs)) (fun xs => q (j :: xs))

/-- Sharp bound with no product assumption on either law. -/
theorem exactLimit (w b n : Nat) (p q : List Nat → Nat) (h : covers w b n p q) :
    mass w n p * (w+b)^n ≤ mass (w+b) n q * w^n := by
  induction n generalizing p q with
  | zero => simpa [mass, covers] using h
  | succ n ih =>
    have step := oneCoordinate w b
      (fun i => mass w n (fun xs => p (i :: xs)) * (w+b)^n)
      (fun j => mass (w+b) n (fun xs => q (j :: xs)) * w^n)
      (fun i hi j ij hj => ih _ _ (h i hi j ij hj))
    rw [← scale, ← scale, Nat.mul_assoc, Nat.mul_assoc _ (w^n)] at step
    simpa only [mass, Nat.pow_succ] using step

theorem flatMass (w n : Nat) : mass w n (fun _ => 1) = w^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mass, ih, constant, List.length_range, Nat.pow_succ, Nat.mul_comm w]

theorem flatCovers (w b n : Nat) : covers w b n (fun _ => 1) (fun _ => 1) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact fun _ _ _ _ _ => ih

set_option exponentiation.threshold 5000 in
/-- 512 equal intervals give 1,440 bytes. Even the interval gate alone
    has probability below 2^(-323) in the exact full-shift model. -/
theorem nineBits :
    1280 * 9 = 1440 * 8 ∧ (2*524091+1)/512 = 2047 ∧
    (2:Nat)^323 * 2047^1280 < (2047+2*196)^1280 := by decide +kernel

#print axioms oneCoordinate
#print axioms exactLimit
#print axioms flatMass
#print axioms flatCovers
#print axioms nineBits
end LatticePost.GateLimit
