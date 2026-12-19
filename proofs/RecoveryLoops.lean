import RecoveryExec

/-! The C decoder has a descending unsigned coefficient loop and an
    ascending size_t byte loop. Execute the byte stores in a shared array.
    Only the current message slice is writable. Addresses outside it are
    preserved, including the label and tag at lower addresses. -/
namespace LatticePost.Reference.CSource.Recovery.Loops
open Stream (Byte)
open Seeded (Bytes)
open CValue

abbrev Memory := Nat → Byte
def write (a : Memory) (address : Nat) (v : Byte) : Memory :=
  fun j => if j = address then v else a j

def inner (k base len : Nat) : Nat → Nat → Memory → Nat → Memory × Nat
  | 0, _, a, c => (a,c)
  | fuel+1, j, a, c =>
    if j < len then
      let q := update c k (a (base+j)).val
      inner k base len fuel ((j+1)%2^64) (write a (base+j) (Fin.ofNat 256 q.1)) q.2
    else (a,c)

def slice (a : Memory) (offset b : Nat) : Bytes b := fun j => a (offset+j.val)

theorem stores (k base len b j : Nat) (a : Memory) (c : Nat)
    (endAt : j+b = len) (fits : len < 2^64) :
    let r := inner k base len (b+1) j a c
    (slice r.1 (base+j) b,r.2) = bytes k (slice a (base+j) b) c ∧
    ∀ t, t < base+j ∨ base+len ≤ t → r.1 t = a t := by
  induction b generalizing j a c with
  | zero =>
    have h : ¬ j < len := by omega
    simp [inner,h,bytes]
  | succ b ih =>
    let q := update c k (a (base+j)).val
    let next := write a (base+j) (Fin.ofNat 256 q.1)
    let r := inner k base len (b+1) (j+1) next q.2
    have more : j < len := by omega
    have inc : (j+1)%2^64 = j+1 := Nat.mod_eq_of_lt (by omega)
    have same : slice next (base+(j+1)) b = Radix.tail (slice a (base+j) (b+1)) := by
      funext t
      simp [slice,next,write,Radix.tail,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    obtain ⟨eq,keep⟩ := ih (j+1) next q.2 (by omega)
    rw [same] at eq
    have head : r.1 (base+j) = Fin.ofNat 256 q.1 := by
      exact (keep (base+j) (Or.inl (by omega))).trans (by simp [next,write])
    rw [inner,if_pos more,inc]
    change (slice r.1 (base+j) (b+1),r.2) = _ ∧ ∀ t, _ → r.1 t = a t
    constructor
    · rw [bytes]
      have first : (slice a (base+j) (b+1) 0) = a (base+j) := by simp [slice]
      simp only [first]
      change _ = (Radix.cons (Fin.ofNat 256 q.1)
        (bytes k (Radix.tail (slice a (base+j) (b+1))) q.2).1,
        (bytes k (Radix.tail (slice a (base+j) (b+1))) q.2).2)
      rw [← eq]
      refine Prod.ext ?_ rfl
      funext t
      cases t using Fin.cases with
      | zero => simpa [slice,Radix.cons] using head
      | succ t =>
        change r.1 (base+j+(t.val+1)) = r.1 (base+(j+1)+t.val)
        rw [show base+j+(t.val+1) = base+(j+1)+t.val by omega]
    · intro t h
      exact (keep t (by omega)).trans (by simp [next,write,show t ≠ base+j by omega])

def pass {b : Nat} (k base : Nat) (a : Bytes b) (c : Nat) : Bytes b × Nat :=
  let mem : Memory := fun t => if h : t-base < b then a ⟨t-base,h⟩ else 0
  let r := inner k base b (b+1) 0 mem c
  (slice r.1 base b,r.2)

theorem passEq {b : Nat} (k base : Nat) (a : Bytes b) (c : Nat) (fits : b < 2^64) :
    pass k base a c = bytes k a c := by
  let mem : Memory := fun t => if h : t-base < b then a ⟨t-base,h⟩ else 0
  have eq : slice mem base b = a := by
    funext i
    simp [slice,mem,i.isLt]
  have h := (stores k base b b 0 mem c (by omega) fits).1
  simp only [Nat.add_zero,eq] at h
  exact h

variable {b n : Nat}

def body (k w base : Nat) (z : Int) (a : Bytes b) : Result b :=
  let m := magnitude z
  let pre := [Decision.negative (decide (z < 0)), .zero (decide (m = 0))]
  if reject m k w then
    (none, if m = 0 then pre else pre ++ [.outside true])
  else
    let q := pass k base a (firstCarry z m k w)
    (if q.2 = 0 then some q.1 else none,
      pre ++ [.outside false,.positive (decide (z > 0)),.overflow (decide (q.2 ≠ 0))])

theorem bodyEq (k w base : Nat) (z : Int) (a : Bytes b) (fits : b < 2^64) :
    body k w base z a = step k w z a := by
  simp only [body,step,passEq _ _ _ _ fits]

/-- The false post-decrement guard also writes its dead local, without
    reading a field at the wrapped offset. A rejection ends the scan. -/
def outer (k w base : Nat) (z : Nat → Int) : Nat → Nat → Result b → Result b
  | 0, _, r => r
  | fuel+1, i, r =>
    let j := sub32 i 1
    if i > 0 then
      match r.1 with
      | none => r
      | some a =>
        let q := body k w base (z j) a
        if q.1.isNone then (none,r.2 ++ q.2)
        else outer k w base z fuel j (q.1,r.2 ++ q.2)
    else r

def advance (k w : Nat) (r : Result b) (v : Int) : Result b :=
  match r.1 with
  | none => r
  | some a =>
    let q := step k w v a
    (q.1,r.2 ++ q.2)

private theorem stopped (k w : Nat) (xs : List Int) (ds : List Decision) :
    xs.foldl (advance (b := b) k w) (none,ds) = (none,ds) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem countdown (k w base : Nat) (z : Nat → Int) (r : Result b)
    (fits : b < 2^64) (count : n < 2^32) :
    outer k w base z (n+1) n r =
      ((List.range n).map z).reverse.foldl (advance k w) r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have dec : sub32 (n+1) 1 = n :=
      (subExact count (by omega)).trans (by omega)
    rw [outer,if_pos (Nat.succ_pos _),dec,List.range_succ,List.map_append,
      List.reverse_append,List.map_singleton,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      List.foldl_cons]
    obtain ⟨oa,ds⟩ := r
    cases oa with
    | none => exact (stopped k w _ _).symm
    | some a =>
      simp only [advance,bodyEq k w base _ _ fits]
      cases step k w (z n) a with
      | mk v log =>
        cases v with
        | none => exact (stopped k w _ _).symm
        | some a => exact ih _ (by omega)

private theorem fold (k w : Nat) (z : Fin n → Int) :
    (List.ofFn z).reverse.foldl (advance (b := b) k w) (some (fun _ => 0),[]) =
      scan b k w z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.reverse_cons,List.foldl_append,ih,scan]
    cases scan b k w (fun j : Fin n => z j.succ) with
    | mk v ds => cases v <;> rfl

def fetch (z : Fin n → Int) (i : Nat) := if h : i < n then z ⟨i,h⟩ else 0

theorem loops (k w base : Nat) (z : Fin n → Int) (fits : b < 2^64) (count : n < 2^32) :
    outer k w base (fetch z) (n+1) n (some (fun _ => 0),[]) = scan b k w z := by
  have fields : (List.range n).map (fetch z) = List.ofFn z := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have lt : i < n := by simpa using hi
      simp [fetch,lt]
  rw [countdown _ _ _ _ _ fits count, fields,fold]

def decodeAt (m : Mode) (i : Wire.ProfileId) (xs : List Byte) : Result (capacity m i) :=
  let l := layout m
  outer (radix (Wire.code i).val) (CValue.u32 (width m (Wire.code i).val)) l.head
    (fetch (response m xs)) (l.count+1) l.count (some (fun _ => 0),[])

theorem decodeAtEq : decodeAt = decode := by
  funext m i xs
  have fits : capacity m i < 2^64 := by cases m <;> revert i <;> decide +kernel
  have count : (layout m).count < 2^32 := by cases m <;> decide +kernel
  unfold decodeAt decode
  exact loops _ _ _ _ fits count

@[csimp] theorem compileLoops : decodeAt = fastDecode := decodeAtEq.trans useFastDecode

theorem exitCounter : sub32 0 1 = 4294967295 := by decide +kernel

#print axioms compileLoops
#print axioms exitCounter
#print axioms stores
#print axioms passEq
#print axioms countdown
#print axioms loops
#print axioms decodeAtEq
end LatticePost.Reference.CSource.Recovery.Loops
