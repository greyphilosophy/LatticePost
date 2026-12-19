import Codec44

/-! The two byte passes in encode and decode. A pass is recursive in
    byte order, so the quotient is computed from high to low and the
    multiply-add propagates a carry from low to high. -/
namespace LatticePost.Reference.Radix
open PointMass
open Stream (Byte)
open Seeded (Bytes)
open Wire (value valueBound emit emitRead emitTail readEmit)
variable {d k n b : Nat}

def cons (head : Fin d) (rest : Tuple n d) : Tuple (n+1) d :=
  fun i => Fin.cases head rest i

def tail (xs : Tuple (n+1) d) : Tuple n d := fun i => xs i.succ

theorem valueCons (head : Fin d) (rest : Tuple n d) :
    value (cons head rest) = head.val + d * value rest := by
  rw [value]; rfl

theorem widthCap : ∀ i, Wire.radix i ≤ 512 := by decide +kernel

theorem numerator (rem : Fin k) (byte : Byte) :
    256*rem.val + byte.val < 256*k := by omega

theorem numeratorBound (rem : Fin k) (byte : Byte) (small : k ≤ 512) :
    256*rem.val + byte.val ≤ 131071 := by omega

def divide (pos : 0 < k) : {b : Nat} → Bytes b → Bytes b × Fin k
  | 0, a => (a,⟨0,pos⟩)
  | _+1, a =>
    let z := divide pos (tail a)
    let word := 256*z.2.val + (a 0).val
    (cons ⟨word/k,(Nat.div_lt_iff_lt_mul pos).mpr (numerator _ _)⟩ z.1,
      ⟨word%k,Nat.mod_lt _ pos⟩)

theorem divideLaw (pos : 0 < k) (a : Bytes b) :
    (divide pos a).2.val + k * value (divide pos a).1 = value a := by
  induction b with
  | zero => simp [divide,value]
  | succ b ih =>
    have prev := ih (tail a)
    let z := divide pos (tail a)
    change z.2.val + k * value z.1 = value (tail a) at prev
    rw [divide]
    dsimp only
    rw [valueCons]
    change (256*z.2.val+(a 0).val)%k +
      k*((256*z.2.val+(a 0).val)/k + 256*value z.1) =
        (a 0).val + 256*value (tail a)
    rw [Nat.mul_add,← Nat.add_assoc,Nat.mod_add_div,Nat.mul_left_comm k 256,← prev]
    omega

theorem quotient (pos : 0 < k) (a : Bytes b) :
    value a / k = value (divide pos a).1 ∧ value a % k = (divide pos a).2.val :=
  (Nat.div_mod_unique pos).mpr ⟨divideLaw pos a,(divide pos a).2.isLt⟩

def encode (pos : 0 < k) (a : Bytes b) : (n : Nat) → Bytes b × Tuple n k
  | 0 => (a,fun i => Fin.elim0 i)
  | n+1 =>
    let z := divide pos a
    let later := encode pos z.1 n
    (later.1,cons z.2 later.2)

theorem encodeLaw (pos : 0 < k) (a : Bytes b) (n : Nat) :
    value (encode pos a n).1 = value a / k^n ∧
    (encode pos a n).2 = emit k pos n (value a) := by
  induction n generalizing a with
  | zero =>
    rw [encode,Nat.pow_zero,Nat.div_one]
    exact ⟨rfl,funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨div,rem⟩ := quotient pos a
    obtain ⟨upper,ds⟩ := ih (divide pos a).1
    rw [encode]
    dsimp only
    constructor
    · rw [upper,← div,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm k]
    · rw [ds,← div]
      funext i
      cases i using Fin.cases with
      | zero =>
        apply Fin.ext
        change (divide pos a).2.val = value a / k^0 % k
        rw [Nat.pow_zero,Nat.div_one,rem]
      | succ j => exact (congrFun (emitTail (n := n) pos (value a)) j).symm

theorem inputFits (pos : 0 < k) (a : Bytes b) (cap : 256^b ≤ k^n) :
    (∀ i, ((encode pos a n).1 i).val = 0) ∧
      (encode pos a n).2 = emit k pos n (value a) := by
  have h := encodeLaw pos a n
  have zero := h.1.trans (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (valueBound a) cap))
  refine ⟨?_,h.2⟩
  intro i
  rw [← emitRead (by decide : 0 < 256) (encode pos a n).1,zero]
  simp [emit]

theorem nextCarry (byte : Byte) (digit : Fin k) : digit.val + k*byte.val < k*256 := by
  have h := Nat.mul_le_mul_left k (show byte.val+1 ≤ 256 by omega)
  rw [Nat.mul_succ] at h
  omega

theorem carryBound (byte : Byte) (digit : Fin k) (small : k ≤ 512) :
    digit.val + k*byte.val ≤ 131071 := by
  have := nextCarry byte digit
  omega

def multiply (digit : Fin k) : {b : Nat} → Bytes b → Bytes b × Fin k
  | 0, a => (a,digit)
  | _+1, a =>
    let word := digit.val + k*(a 0).val
    let z := multiply ⟨word/256,(Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr
      (nextCarry _ _)⟩ (tail a)
    (cons (Fin.ofNat 256 word) z.1,z.2)

theorem multiplyLaw (digit : Fin k) (a : Bytes b) :
    value (multiply digit a).1 + 256^b * (multiply digit a).2.val =
      digit.val + k * value a := by
  induction b generalizing digit with
  | zero => simp [value,multiply]
  | succ b ih =>
    let w := digit.val + k*(a 0).val
    let r : Fin k := ⟨w/256,(Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr
      (nextCarry _ _)⟩
    let z := multiply r (tail a)
    have prev : value z.1 + 256^b*z.2.val = w/256 + k*value (tail a) := ih r (tail a)
    rw [multiply]
    dsimp only
    rw [valueCons]
    change w%256 + 256*value z.1 + 256^(b+1)*z.2.val =
      digit.val + k*((a 0).val + 256*value (tail a))
    rw [Nat.pow_succ,Nat.mul_comm (256^b),Nat.mul_assoc 256, Nat.add_assoc,
      ← Nat.mul_add,prev,Nat.mul_add,Nat.mul_add k, Nat.mul_left_comm k 256,
      ← Nat.add_assoc, Nat.mod_add_div]
    unfold w
    omega

def decode (b : Nat) : {n : Nat} → Tuple n k → Option (Bytes b)
  | 0, _ => some (fun _ => 0)
  | _+1, xs =>
    match decode b (tail xs) with
    | none => none
    | some a =>
      let z := multiply (xs 0) a
      if z.2.val = 0 then some z.1 else none

theorem decodeLaw (b : Nat) (pos : 0 < k) (xs : Tuple n k) :
    decode b xs =
      if value xs < 256^b then some (emit 256 (by decide) b (value xs)) else none := by
  induction n with
  | zero =>
    rw [decode,value,if_pos (Nat.pow_pos (by decide))]
    apply congrArg some
    funext i
    exact Fin.ext (by simp [emit])
  | succ n ih =>
    rw [decode,ih]
    by_cases fit : value (tail xs) < 256^b
    · rw [if_pos fit]
      let a := emit 256 (by decide) b (value (tail xs))
      let z := multiply (xs 0) a
      have eq : value z.1 + 256^b*z.2.val = value xs := by
        have h := multiplyLaw (xs 0) a
        rw [show value a = _ from readEmit _ _ fit] at h
        exact h
      have div := (Nat.div_mod_unique (Nat.pow_pos (by decide : 0 < 256))).mpr
        ⟨eq,valueBound _⟩
      change (if z.2.val = 0 then some z.1 else none) = _
      by_cases good : value xs < 256^b
      · have noCarry := div.1.symm.trans (Nat.div_eq_of_lt good)
        have full := div.2.symm.trans (Nat.mod_eq_of_lt good)
        rw [if_pos noCarry,if_pos good,← full,emitRead]
      · have carry : z.2.val ≠ 0 := by
          intro e
          rw [e,Nat.mul_zero,Nat.add_zero] at eq
          exact good (eq ▸ valueBound z.1)
        rw [if_neg carry,if_neg good]
    · have truncated : 256^b ≤ value (tail xs) := Nat.le_of_not_lt fit
      have le := Nat.mul_le_mul_right (value (tail xs)) (show 1 ≤ k by omega)
      rw [Nat.one_mul] at le
      have full : 256^b ≤ value xs := by
        change 256^b ≤ (xs 0).val + k*value (tail xs)
        omega
      rw [if_neg fit,if_neg (Nat.not_lt_of_le full)]

theorem roundTrip (pos : 0 < k) (a : Bytes b) (cap : 256^b ≤ k^n) :
    decode b (encode pos a n).2 = some a := by
  rw [decodeLaw _ pos,(encodeLaw pos a n).2,
    readEmit pos _ (Nat.lt_of_lt_of_le (valueBound a) cap),if_pos (valueBound a),emitRead]

theorem encode44 (i : Wire.ProfileId) (msg : Bytes (Codec44.capacity i)) :
    (∀ j, ((encode (Wire.radixPos i) msg 1024).1 j).val = 0) ∧
      (encode (Wire.radixPos i) msg 1024).2 = Codec44.digits i msg :=
  inputFits _ _ (Codec44.capacities i).1

theorem encode65 (p : Wire.Payload) :
    (∀ j, ((encode (Wire.radixPos p.idx) p.data 1280).1 j).val = 0) ∧
      (encode (Wire.radixPos p.idx) p.data 1280).2 = (Wire.asFrame p).word :=
  inputFits _ _ (Wire.capacities p.idx).1

theorem decode44 (i : Wire.ProfileId) (z : Codec44.Response) :
    (if ∀ j, z j ≠ 0 ∧ (z j).natAbs ≤ Codec44.width i * Wide.halfRadix i
      then decode (Codec44.capacity i) (Codec44.readDigits i z) else none) =
    Codec44.decodeResponse i z := by
  rw [decodeLaw _ (Wire.radixPos i)]
  dsimp only [Codec44.decodeResponse]
  split
  · rename_i ok
    split
    · rename_i fits
      rw [if_pos (And.intro ok fits)]
    · rename_i tooBig
      rw [if_neg (fun h => tooBig h.2)]
  · rename_i bad
    rw [if_neg (fun h => bad h.1)]

theorem decode65 (i : Wire.ProfileId) (z : Wire.Response) :
    let m := Wire.candidateFrame i z
    (if ∀ j, Wide.ForgeryGame.lo m j ≤ z j ∧ z j < Wide.ForgeryGame.lo m j + (Wide.width i : Int)
      then (decode (Wire.capacity m.idx) m.word).map (fun x => (⟨m.idx,x⟩ : Wire.Payload))
      else none) = Wire.recoverZ i z := by
  dsimp only [Wire.recoverZ,Wire.recover]
  split
  · rw [decodeLaw _ (Wire.radixPos _)]
    split <;> rfl
  · rfl

#print axioms numeratorBound
#print axioms carryBound
#print axioms divideLaw
#print axioms inputFits
#print axioms multiplyLaw
#print axioms decodeLaw
#print axioms roundTrip
#print axioms encode44
#print axioms encode65
#print axioms decode44
#print axioms decode65
end LatticePost.Reference.Radix
