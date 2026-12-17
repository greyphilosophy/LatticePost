import StreamComparison

/-! Little-endian fixed-width integers with explicit capacity checks. -/
namespace LatticePost.Wire
open Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

variable {d w : Nat}

def value {d : Nat} : {n : Nat} → Tuple n d → Nat
  | 0, _ => 0
  | _+1, x => (x 0).val + d * value (fun i => x i.succ)

/-- Avoid constructing one nested index translation per digit when running
    the specification. The compiler uses this proved equality. -/
def foldValue {d n : Nat} (x : Tuple n d) :=
  (List.ofFn x).foldr (fun a v => a.val + d*v) 0

theorem foldEq (x : Tuple n d) : value x = foldValue x := by
  induction n with
  | zero => rw [value,foldValue,List.ofFn_zero]; rfl
  | succ n ih => rw [value,ih,foldValue,foldValue,List.ofFn_succ (n := n)]; rfl

@[csimp] theorem useFold : @value = @foldValue := by funext d n x; exact foldEq _

def emit (d : Nat) (pos : 0 < d) (n v : Nat) : Tuple n d :=
  fun i => ⟨(v / d^i.val) % d, Nat.mod_lt _ pos⟩

theorem valueBound (x : Tuple n d) : value x < d^n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    have h := Nat.mul_le_mul_left d (Nat.succ_le_of_lt (ih (fun i => x i.succ)))
    rw [Nat.mul_succ] at h
    rw [value,Nat.pow_succ,Nat.mul_comm (d^n)]
    have := (x 0).isLt
    omega

theorem emitTail (pos : 0 < d) (v : Nat) :
    (fun i : Fin n => emit d pos (n+1) v i.succ) = emit d pos n (v / d) := by
  funext i
  apply Fin.ext
  simp only [emit,Fin.val_succ,Nat.pow_succ,Nat.div_div_eq_div_mul,Nat.mul_comm d]

theorem readEmit (pos : 0 < d) (v : Nat) (fits : v < d^n) :
    value (emit d pos n v) = v := by
  induction n generalizing v with
  | zero => rw [value]; simp at fits; omega
  | succ n ih =>
    rw [Nat.pow_succ] at fits
    rw [value,emitTail,ih _ ((Nat.div_lt_iff_lt_mul pos).mpr fits)]
    simp only [emit,Fin.val_zero,Nat.pow_zero,Nat.div_one,Nat.mod_add_div]

theorem emitRead (pos : 0 < d) (x : Tuple n d) : emit d pos n (value x) = x := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    cases i using Fin.cases with
    | zero =>
      apply Fin.ext
      rw [value]
      simp only [emit,Fin.val_zero,Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (x 0).isLt]
    | succ i =>
      have h := congrFun (emitTail (n := n) pos (value x)) i
      rw [value,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (x 0).isLt,Nat.zero_add,ih] at h
      rw [value]
      exact h

def octets (k : Nat) (x : Tuple n d) : Bytes k := emit 256 (by decide) k (value x)

/-- Compute the integer once before materializing its bytes. -/
def octetList (k : Nat) (x : Tuple n d) : List Byte :=
  let v := value x
  List.ofFn (emit 256 (by decide) k v)

theorem octetListEq (k : Nat) (x : Tuple n d) : octetList k x = List.ofFn (octets k x) := rfl

theorem octetValue (x : Tuple n d) (bound : d^n ≤ 256^w) :
    value (octets w x) = value x :=
  readEmit _ _ (Nat.lt_of_lt_of_le (valueBound x) bound)

theorem packRound (x : Tuple n d) (pos : 0 < d) (bound : d^n ≤ 256^w) :
    emit d pos n (value (octets w x)) = x := by
  rw [octetValue x bound,emitRead]

def front (n : Nat) (xs : List Byte) : Bytes n :=
  let data := xs.toArray
  fun i => data[i.val]?.getD 0

theorem readPrefix (x : Bytes n) (ys : List Byte) :
    front n (List.ofFn x ++ ys) = x := by
  funext i
  have h : i.val < (List.ofFn x).length := by simp
  simp only [front,List.getElem?_toArray,List.getElem?_append_left h,List.getElem?_eq_getElem h,
    List.getElem_ofFn,Option.getD_some]

theorem wholePrefix (x : Bytes n) : front n (List.ofFn x) = x := by
  simpa using readPrefix x []

theorem afterPrefix (x : Bytes n) (ys : List Byte) :
    (List.ofFn x ++ ys).drop n = ys := List.drop_left' List.length_ofFn

#print axioms useFold
#print axioms valueBound
#print axioms readEmit
#print axioms emitRead
#print axioms packRound
#print axioms readPrefix
#print axioms afterPrefix
end
end LatticePost.Wire
