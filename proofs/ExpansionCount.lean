import ExpansionTable
import StreamMoment
import WireHint

/-! An exact count for position-dependent rejection. Reduce the state
    to the number of insertions still needed. Each byte is independent
    only when interpreting the finite count as a probability. -/
namespace LatticePost.Reference.Expansion
open PointMass ClassicalGame
open Stream (Byte)

def remaining (r : Nat) (b : Byte) := if b.val ≤ 256-r then r-1 else r

def shortage (r : Nat) (xs : List Byte) :=
  if xs.foldl remaining r = 0 then 0 else 1

theorem splitRange (n t a b : Nat) :
    total (List.range n) (fun j => if j < t then a else b) =
      min n t * a + (n-t)*b := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [List.range_succ,sumAppend,ih,total,total]
    by_cases h : n < t
    · rw [if_pos h,Nat.min_eq_left (Nat.le_of_lt h),Nat.min_eq_left (by omega : n+1 ≤ t),
        show n-t = 0 by omega,show n+1-t = 0 by omega,Nat.succ_mul]
      simp
    · rw [if_neg h,Nat.min_eq_right (by omega : t ≤ n),
        Nat.min_eq_right (by omega : t ≤ n+1),show n+1-t = n-t+1 by omega,Nat.succ_mul]
      simp [Nat.add_assoc]

theorem splitBytes (k a b : Nat) (small : k < 256) :
    total (digits 256).xs (fun x => if x.val ≤ 256-(k+1) then a else b) =
      k*b+(256-k)*a := by
  have h : ∀ j : Nat, j ≤ 256-(k+1) ↔ j < 256-k := fun j => by omega
  simp only [h]
  have e := splitRange 256 (256-k) a b
  rw [← Wire.Sparse.allValues,sumMap,Nat.min_eq_right (by omega : 256-k ≤ 256),
    show 256-(256-k) = k by omega,Nat.add_comm] at e
  unfold digits
  dsimp only
  exact e

theorem productStep (n : Nat) (f : List Byte → Nat) :
    total (tuples (n+1) 256).xs (fun x => f (List.ofFn x)) =
    total (digits 256).xs (fun b => total (tuples n 256).xs (fun x => f (b::List.ofFn x))) := by
  let push := fun z : Byte × Tuple n 256 => fun k : Fin (n+1) =>
    Fin.cases (motive := fun _ => Byte) z.1 z.2 k
  let pop := fun f : Tuple (n+1) 256 => (f 0, fun i : Fin n => f i.succ)
  let box := relabel (product (digits 256) (tuples n 256)) push pop
    (by intro z; rfl) (by intro f; funext i; cases i using Fin.cases <;> rfl)
  rw [Stream.sameSpace _ box]
  change total ((product (digits 256) (tuples n 256)).xs.map push) _ = _
  rw [sumMap,prodSum]
  simp only [List.ofFn_succ (n := n),push,Fin.cases_zero,Fin.cases_succ]

def number (n r : Nat) :=
  total (tuples n 256).xs (fun x => shortage r (List.ofFn x))

theorem noNeed (xs : List Byte) : xs.foldl remaining 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [remaining,ih]

theorem exactCount (n r : Nat) (fit : r ≤ 256) : number n r = walk n r := by
  induction n generalizing r with
  | zero =>
    cases r <;> simp [number,shortage,constant,Space.size,walk]
  | succ n ih =>
    cases r with
    | zero => simp only [number,shortage,noNeed,if_true,constant,Nat.mul_zero,walk]
    | succ k =>
      rw [number,productStep n (shortage (k+1)),walk]
      have per (b : Byte) :
          total (tuples n 256).xs (fun x => shortage (k+1) (b::List.ofFn x)) =
          if b.val ≤ 256-(k+1) then walk n k else walk n (k+1) := by
        change number n (remaining (k+1) b) = _
        rw [remaining]
        split
        · exact ih k (by omega)
        · exact ih _ fit
      simp only [per,splitBytes k _ _ fit]

#print axioms exactCount
end LatticePost.Reference.Expansion
