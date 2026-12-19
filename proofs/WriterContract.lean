import WriterReadback

/-! Transcribe the WP frame and three byte postconditions as a relation.
    Any sequence satisfying them has the same final memory as the extracted
    writer. The correspondence of specification languages requires review. -/
namespace LatticePost.Reference.CSource.Writer
open CValue

def merge (byte : Fin 256) (x : Nat) := Fin.ofNat 256 (byte.val ||| (x % 256))

def post (base i bits v : Nat) (a out : Memory) : Prop :=
  let off := narrow (i*bits)
  let pos := base + off/8
  let skip := off &&& 7
  let word := narrow ((v &&& sub32 (narrow (1 <<< bits)) 1) <<< skip)
  (∀ k, k < base + i*bits/8 ∨ base + ((i+1)*bits-1)/8 < k → out k = a k) ∧
  out pos = merge (a pos) word ∧
  (add32 skip bits > 8 → out (pos+1) = merge (a (pos+1)) (word >>> 8)) ∧
  (add32 skip bits > 16 → out (pos+2) = merge (a (pos+2)) (word >>> 16))

theorem mergeVal (x : Fin 256) (v : Nat) : (merge x v).val = x.val ||| (v%256) :=
  Nat.mod_eq_of_lt (Nat.or_lt_two_pow (n := 8) x.isLt (Nat.mod_lt _ (by decide)))

theorem postIff {bits i : Nat} (ok : Bits.supported bits) (fit : i*bits < 2^32)
    {base v : Nat} {a out : Memory} :
    post base i bits v a out ↔ out = run base i bits v a := by
  have width := Bits.widthBound ok i
  have lim := bounds ok i v
  have off : narrow (i*bits) = i*bits := Nat.mod_eq_of_lt fit
  have one : narrow (1 <<< bits) = 1 <<< bits := Nat.mod_eq_of_lt lim.2.1
  have mask : sub32 (1 <<< bits) 1 = 2^bits-1 := by
    rw [subExact lim.2.1 (by rw [Nat.one_shiftLeft]; exact Nat.two_pow_pos _),Nat.one_shiftLeft]
  have word : narrow ((v &&& (2^bits-1)) <<< (i*bits &&& 7)) =
      (v &&& (2^bits-1)) <<< (i*bits &&& 7) := Nat.mod_eq_of_lt lim.2.2.2
  have add : add32 (i*bits &&& 7) bits = i*bits%8+bits := by
    rw [add32,Bits.skipEq,Nat.mod_eq_of_lt (by omega)]
  simp only [post,off,one,mask,word,add,Nat.succ_mul]
  constructor
  · intro h
    obtain ⟨frame,low,mid,high⟩ := h
    funext k
    by_cases before : k < base
    · rw [frame k (by omega)]
      exact (unchanged _ _ (fun _ _ => by omega)).symm
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt before)
    apply Fin.ext
    rw [runEq ok fit]
    dsimp only [Bits.piece]
    split
    · rename_i eq
      rw [eq,low,mergeVal]
    · rename_i first
      split
      · rename_i second
        rw [second.2,← Nat.add_assoc,mid (by rw [Bits.skipEq] at second; exact second.1),mergeVal]
      · rename_i second
        split
        · rename_i third
          rw [third.2,← Nat.add_assoc,high (by rw [Bits.skipEq] at third; exact third.1),mergeVal]
        · rename_i third
          rw [Bits.skipEq] at second third
          rw [frame _ (by omega),Nat.or_zero]
  · rintro rfl
    refine ⟨?_,?_,?_,?_⟩
    · intro k miss
      apply unchanged
      intro j mem
      have touch := (footprint ok fit v j).mp mem
      unfold Bits.touches at touch
      omega
    · apply Fin.ext
      rw [runEq ok fit,mergeVal]
      simp only [Bits.piece,↓reduceIte]
    · intro test
      apply Fin.ext
      rw [Nat.add_assoc,runEq ok fit,mergeVal]
      have guard : (i*bits &&& 7)+bits > 8 := by rwa [Bits.skipEq]
      simp only [Bits.piece,show i*bits/8+1 ≠ i*bits/8 by omega,guard,↓reduceIte,and_self]
    · intro test
      apply Fin.ext
      rw [Nat.add_assoc,runEq ok fit,mergeVal]
      have guard : (i*bits &&& 7)+bits > 16 := by rwa [Bits.skipEq]
      simp [Bits.piece,guard]

def steps (base bits : Nat) : {n : Nat} → (Fin n → Nat) → Nat → Memory → Memory → Prop
  | 0, _, _, a, out => out = a
  | _+1, xs, i, a, out =>
    ∃ mid, post base i bits (xs 0) a mid ∧ steps base bits (fun j => xs j.succ) (i+1) mid out

theorem stepsEq {bits n i base : Nat} (ok : Bits.supported bits) (fit : (i+n)*bits < 2^32)
    {xs : Fin n → Nat} {a out : Memory} (h : steps base bits xs i a out) :
    out = (execute base bits xs i a).1 := by
  induction n generalizing i a with
  | zero => exact h
  | succ n ih =>
    have next : (i+1+n)*bits < 2^32 := by rwa [Nat.add_right_comm,Nat.add_assoc]
    have off := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right bits (Nat.le_add_right i (n+1))) fit
    rw [steps] at h
    obtain ⟨mid,one,rest⟩ := h
    rw [(postIff ok off).mp one] at rest
    exact ih next rest

theorem contractPack {bits n b base : Nat} (ok : Bits.supported bits)
    (fit : n*bits ≤ 8*b) (size : 8*b < 2^32) {xs : Fin n → Nat} {a out : Memory}
    (zero : cleared base b a) (h : steps base bits xs 0 a out) :
    slice base b out = Wire.octets b (digits bits xs) ∧
    (∀ j : Fin n, fieldRead (Bits.read (slice base b out)) j.val bits = xs j % 2^bits) ∧
    (∀ k, k < base ∨ base+b ≤ k → out k = a k) := by
  have small := Nat.lt_of_le_of_lt fit size
  rw [stepsEq ok (by rwa [Nat.zero_add]) h]
  exact ⟨(encode ok small _ _ _ _ zero).trans (Bits.packEq ok _ _),
    readback ok fit small base xs a zero,fun k => (access ok (by rwa [Nat.zero_add]) size base xs a k).2⟩

#print axioms postIff
#print axioms stepsEq
#print axioms contractPack
end LatticePost.Reference.CSource.Writer
