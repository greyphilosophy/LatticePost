import WriterSequence

/-! A finite implementation for running the source-derived operations.
    Relate every byte to the functional memory and check every address
    independently so that a truncated array cannot silently pass. -/
namespace LatticePost.Reference.CSource.Writer

abbrev Buffer := Array (Fin 256)

def represents (buf : Buffer) (a : Memory) :=
  ∀ k, k < buf.size → buf[k]? = some (a k)

def modify (base : Nat) (buf : Buffer) (op : Nat × Nat) : Buffer :=
  buf.modify (base + op.1) fun byte => Fin.ofNat 256 (byte.val ||| op.2)

theorem updates (base : Nat) (ops : List (Nat × Nat)) (buf : Buffer) (a : Memory)
    (h : represents buf a) :
    (ops.foldl (modify base) buf).size = buf.size ∧
      represents (ops.foldl (modify base) buf) (ops.foldl (store base) a) := by
  induction ops generalizing buf a with
  | nil => exact ⟨rfl,h⟩
  | cons op ops ih =>
    have size : (modify base buf op).size = buf.size := Array.size_modify
    have same : represents (modify base buf op) (store base a op) := by
      intro k lt
      rw [size] at lt
      rw [modify,Array.getElem?_modify,h k lt,store]
      by_cases eq : k = base + op.1
      · simp [eq]
      · simp [eq,Ne.symm eq]
    exact ⟨(ih _ _ same).1.trans size,(ih _ _ same).2⟩

def writeArray (base bits : Nat) : {n : Nat} → (Fin n → Nat) → Nat → Buffer → Buffer
  | 0, _, _, buf => buf
  | _+1, xs, i, buf =>
    writeArray base bits (fun j => xs j.succ) (i+1)
      ((plan i bits (xs 0)).foldl (modify base) buf)

theorem writeArrayEq {n : Nat} (base bits i : Nat) (xs : Fin n → Nat)
    (buf : Buffer) (a : Memory) (h : represents buf a) :
    (writeArray base bits xs i buf).size = buf.size ∧
      represents (writeArray base bits xs i buf) (execute base bits xs i a).1 := by
  induction n generalizing i buf a with
  | zero => exact ⟨rfl,h⟩
  | succ n ih =>
    have step := updates base (plan i bits (xs 0)) buf a h
    have tail := ih (i+1) (fun j => xs j.succ) _ _ step.2
    exact ⟨tail.1.trans step.1,tail.2⟩

theorem finite {bits n base b : Nat} (ok : Bits.supported bits)
    (fit : n*bits = 8*b) (small : 8*b < 2^32) (xs : Fin n → Nat)
    (buf : Buffer) (a : Memory) (h : represents buf a)
    (space : base+b ≤ buf.size) (zero : cleared base b a) :
    let out := writeArray base bits xs 0 buf
    out.size = buf.size ∧
    (∀ k ∈ (execute base bits xs 0 a).2, k < buf.size) ∧
    (∀ k < buf.size, k < base ∨ base+b ≤ k → out[k]? = buf[k]?) ∧
    (∀ j : Fin b, out[base+j.val]? = some (Wire.octets b (digits bits xs) j)) := by
  have eq := writeArrayEq base bits 0 xs buf a h
  have bound := access (i := 0) ok (by simp only [Nat.zero_add,fit,Nat.le_refl]) small base xs a
  refine ⟨eq.1,fun k hk => Nat.lt_of_lt_of_le ((bound k).1 hk).2 space,?_,?_⟩
  · intro k lt outside
    rw [eq.2 k (by rwa [eq.1]),(bound k).2 outside,h k lt]
  · intro j
    rw [eq.2 _ (by rw [eq.1]; omega),← Bits.packEq ok,← encode ok (by rwa [fit]) _ _ _ _ zero]
    rfl

#print axioms writeArrayEq
#print axioms finite
end LatticePost.Reference.CSource.Writer
