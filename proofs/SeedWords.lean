import SeedBytes

/-! Conditional ideal-stream sampling for one polynomial. Even when
    a prefix is too short, leave its rejected words in place and fill
    any missing output slots with independent uniform digits. -/
namespace LatticePost.Seeded
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

structure Codec (w q : Nat) where
  read : Fin w → Option (Fin q)
  write : Fin w → Fin q → Fin w
  hit : ∀ x a y, read x = some a → read (write x y) = some y
  undo : ∀ x a y, read x = some a → write (write x y) a = x

namespace Codec
variable {w q : Nat} (c : Codec w q)

/-- The returned second list holds the original accepted digits,
    followed by any unused independent continuation digits. -/
def swap : List (Fin w) → List (Fin q) → List (Fin w) × List (Fin q)
  | [], ys => ([],ys)
  | x::xs, [] => (x::xs,[])
  | x::xs, y::ys =>
      match c.read x with
      | none =>
        let p := swap xs (y::ys)
        (x::p.1,p.2)
      | some a =>
        let p := swap xs ys
        (c.write x y::p.1,a::p.2)

theorem lengths (xs : List (Fin w)) (ys : List (Fin q)) :
    (c.swap xs ys).1.length = xs.length ∧ (c.swap xs ys).2.length = ys.length := by
  induction xs generalizing ys with
  | nil => simp [swap]
  | cons x xs ih =>
    cases ys with
    | nil => simp [swap]
    | cons y ys =>
      cases e : c.read x <;> simp [swap,e,(ih _).1,(ih _).2]

theorem twice (xs : List (Fin w)) (ys : List (Fin q)) :
    c.swap (c.swap xs ys).1 (c.swap xs ys).2 = (xs,ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      cases e : c.read x with
      | some a => simp only [swap,e,c.hit x a y e,c.undo x a y e,ih]
      | none =>
        have tail := ih (y::ys)
        have len := (c.lengths xs (y::ys)).2
        cases h : c.swap xs (y::ys) with
        | mk vs ds =>
          cases ds with
          | nil => simp [h] at len
          | cons d ds =>
            simp only [h] at tail
            simp only [swap,e,h,tail]

theorem pattern (xs : List (Fin w)) (ys : List (Fin q)) :
    (c.swap xs ys).1.map (fun x => (c.read x).isSome) =
    xs.map (fun x => (c.read x).isSome) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      cases e : c.read x with
      | some a => simp only [swap,e,List.map_cons,c.hit x a y e,Option.isSome_some,ih]
      | none => simp only [swap,e,List.map_cons,ih]

theorem accepted (xs : List (Fin w)) (ys : List (Fin q))
    (enough : ys.length ≤ (xs.filterMap c.read).length) :
    (c.swap xs ys).2 = (xs.filterMap c.read).take ys.length := by
  induction xs generalizing ys with
  | nil =>
    have h : ys = [] := by simpa using enough
    subst ys
    rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp [swap]
    | cons y ys =>
      cases e : c.read x with
      | none =>
        simp only [List.filterMap_cons,e] at enough ⊢
        simp only [swap,e,ih (y::ys) enough]
      | some a =>
        simp only [List.filterMap_cons,e,List.length_cons,Nat.succ_le_succ_iff] at enough
        simp only [swap,e,ih ys enough,List.filterMap_cons,List.length_cons,List.take_succ_cons]

abbrev Words (n w : Nat) := {xs : List (Fin w) // xs.length = n}

def lists (n w : Nat) : Space (Words n w) (w^n) :=
  relabel (tuples n w) (fun f => ⟨List.ofFn f,List.length_ofFn⟩)
    (fun xs i => xs.val[i.val]'(by rw [xs.property]; exact i.isLt))
    (by intro f; funext i; exact List.getElem_ofFn _)
    (by
      intro xs
      apply Subtype.ext
      apply List.ext_get
      · exact List.length_ofFn.trans xs.property.symm
      · intro i h k
        simp only [List.get_eq_getElem,List.getElem_ofFn])

variable {d : Nat}

def perm (p : Words n w × Words d q) : Words n w × Words d q :=
  let e := c.lengths p.1.val p.2.val
  (⟨(c.swap p.1.val p.2.val).1,e.1.trans p.1.property⟩,
   ⟨(c.swap p.1.val p.2.val).2,e.2.trans p.2.property⟩)

theorem involution (p : Words n w × Words d q) : c.perm (c.perm p) = p := by
  apply Prod.ext <;> apply Subtype.ext <;> simp only [perm,twice]

/-- Exact joint law of the observed prefix and the resulting digits.
    The test can inspect every rejected word as well as the accepted ones. -/
theorem conditional (test : Words n w → Words d q → R) :
    (avg (lists n w).xs fun xs => avg (lists d q).xs fun ys =>
      test xs (c.perm (xs,ys)).2) =
    avg (lists n w).xs fun xs => avg (lists d q).xs fun ys =>
      test (c.perm (xs,ys)).1 ys := by
  have h := rearrange (lists n w) (lists d q) (fun p => test p.1 (c.perm p).2)
    c.perm c.perm c.involution c.involution
  simp only [involution] at h
  exact h.symm

end Codec

/-- Preserve the ignored top bit of a little-endian 24-bit matrix draw. -/
def matrixWord : Codec 16777216 8380417 where
  read x := if h : x.val % 8388608 < 8380417 then some ⟨_,h⟩ else none
  write x y := ⟨x.val / 8388608 * 8388608 + y.val,by omega⟩
  hit := by
    intro x a y _
    simp only
    split
    · congr 1; apply Fin.ext; simp only; omega
    · omega
  undo := by
    intro x a y h
    split at h
    · cases h; apply Fin.ext; simp only; omega
    · contradiction

/-- The witness digit d represents d-4. A nibble x encodes 4-x. -/
def shortWord : Codec 16 9 where
  read x := if _ : x.val < 9 then some ⟨8-x.val,by omega⟩ else none
  write _ y := ⟨8-y.val,by omega⟩
  hit := by
    intro x a y _
    simp only
    split
    · congr 1; apply Fin.ext; simp only; omega
    · omega
  undo := by
    intro x a y h
    split at h
    · cases h; apply Fin.ext; simp only; omega
    · contradiction

#print axioms Codec.involution
#print axioms Codec.pattern
#print axioms Codec.accepted
#print axioms Codec.conditional
#print axioms matrixWord
#print axioms shortWord
end
end LatticePost.Seeded
