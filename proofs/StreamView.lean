import StreamTable

/-! One length-independent stream per typed input. The setup prefixes
    expose the original rejection pattern and unused bytes. The challenge
    expansion reads its signs and indices from the same stream as queries. -/
namespace LatticePost.Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

abbrev Byte := Fin 256
abbrev Tape := Nat → Byte

def first (n : Nat) (s : Tape) : Bytes n := fun i => s i.val

def prepend (x : Bytes n) (tail : Tape) : Tape :=
  fun i => if h : i < n then x ⟨i,h⟩ else tail (i-n)

theorem headBytes (x : Bytes n) (tail : Tape) : first n (prepend x tail) = x := by
  funext i; simp [first,prepend]

def encoded24 (x : Fin 16777216) (k : Nat) : Byte :=
  ⟨(x.val / 256^k) % 256, by omega⟩

def unpack24 (x y z : Byte) : Nat := x.val + 256*y.val + 65536*z.val

theorem round24 (x : Fin 16777216) :
    unpack24 (encoded24 x 0) (encoded24 x 1) (encoded24 x 2) = x.val := by
  simp only [unpack24,encoded24]
  omega

def packed (x y : Fin 16) : Byte := ⟨x.val + 16*y.val,by omega⟩
theorem nibbles (x y : Fin 16) :
    (packed x y).val % 16 = x.val ∧ (packed x y).val / 16 = y.val := by
  unfold packed; simp only; omega

def matrixPrefix (t : Tuple 341 16777216) : Bytes 1023 :=
  fun i => encoded24 (t ⟨i.val/3,by omega⟩) (i.val%3)

def shortPrefix (t : Tuple 1000 16) : Bytes 500 :=
  fun i => packed (t ⟨2*i.val,by omega⟩) (t ⟨2*i.val+1,by omega⟩)

inductive Address where
  | root (xi : Seed)
  | matrix (rho : Seed) (index : Fin 30)
  | short (s : ShortSeed) (index : Fin 11)
  | challenge (x : Input)
  | ball (v : Seeds)
  | keyHash (rho : Seed) (p : Ordinary.Public)
  | message (tr : Digest) (m : Frame)
  | other (shake128 : Bool) (input : List Byte)

structure Aux where
  tail : Address → Tape
  draw : Seeds → Bytes 256

def view (e : Aux) (r : Roots) (t : Pads) (h : Oracle) (a : Address) : Tape :=
  let tail := e.tail a
  match a with
  | .root xi => prepend (Seeded.encode (r xi)) tail
  | .matrix rho i => prepend (matrixPrefix (t.1 rho i)) tail
  | .short s i => prepend (shortPrefix (t.2 s i)) tail
  | .challenge x => prepend (h x) tail
  | .ball v => prepend (e.draw v) tail
  | _ => tail

theorem consistent (h : Address → Tape) (a : Address) (k l : Nat) (i : Fin k) (le : k ≤ l) :
    first k (h a) i = first l (h a) ⟨i.val,by omega⟩ := rfl

def digest (e : Aux) (rho : Seed) (p : Ordinary.Public) : DigestFn :=
  fun m => first 64 (e.tail (.message (first 64 (e.tail (.keyHash rho p))) m))

theorem digestView (e : Aux) (r : Roots) (t : Pads) (h : Oracle)
    (rho : Seed) (p : Ordinary.Public) (m : Frame) :
    let oracle := view e r t h
    first 64 (oracle (.message (first 64 (oracle (.keyHash rho p))) m)) =
      digest e rho p m := rfl

def ballTape (e : Aux) (v : Seeds) := prepend (e.draw v) (e.tail (.ball v))
def indices (s : Tape) (n : Nat) := List.ofFn fun i : Fin n => s (8+i.val)

def sign (s : Tape) (i : Nat) : Bool := (s (i/8)).val / 2^(i%8) % 2 == 1

def insertAt (s : Tape) (xs : List Term) (j : Byte) : List Term :=
  if h : xs.length < 49 ∧ j.val ≤ 207 + xs.length then
    (j,sign s xs.length)::xs.map fun a =>
      if a.1 = j then (⟨207+xs.length,by omega⟩,a.2) else a
  else xs

def sample (s : Tape) (n : Nat) : List Term :=
  (indices s n).foldl (insertAt s) []

/-- If 49 accepted indices are reached, the remaining bytes are ignored.
    A total fallback is used only on tapes that never finish. -/
theorem stable (s : Tape) (xs : List Term) (ok : xs.length = 49) (ys : List Byte) :
    ys.foldl (insertAt s) xs = xs := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [insertAt,ok,ih]

def expandTape (s : Tape) : Challenge :=
  if ok : (sample s 248).length = 49 then ⟨sample s 248,ok⟩
  else if h : ∃ n, (sample s n).length = 49 then
    ⟨sample s (Classical.choose h),Classical.choose_spec h⟩
  else ⟨List.ofFn (fun i : Fin 49 => (⟨i.val,by omega⟩,false)),List.length_ofFn⟩

def expansion (e : Aux) : Expand := fun v => expandTape (ballTape e v)
def bad (e : Aux) (v : Seeds) : Bool := decide ((sample (ballTape e v) 248).length ≠ 49)

theorem ballView (e : Aux) (r : Roots) (t : Pads) (h : Oracle) (v : Seeds) (ok : bad e v = false) :
    (expansion e v).val = sample (view e r t h (.ball v)) 248 := by
  have eq : (sample (ballTape e v) 248).length = 49 := by simpa [bad] using ok
  rw [show view e r t h (.ball v) = ballTape e v from rfl,expansion,expandTape,dif_pos eq]

#print axioms round24
#print axioms nibbles
#print axioms consistent
#print axioms digestView
#print axioms stable
#print axioms ballView
end
end LatticePost.Stream
