import RecoverySource
import RadixIndex

/-! Matched C decoder. The outer loop descends through the coefficients.
    For each accepted digit the inner loop visits the low byte first.
    A failing test stops both loops immediately. -/
namespace LatticePost.Reference.CSource.Recovery
open CValue Radix
open Stream (Byte)
open Seeded (Bytes)
open Wire (radix radixPos ProfileId)
open Wide (halfRadix)
variable {k h w b n : Nat}

def bytes (k : Nat) : {b : Nat} → Bytes b → Nat → Bytes b × Nat
  | 0, a, c => (a,c)
  | _+1, a, c =>
    let q := update c k (a 0).val
    let next := bytes k (tail a) q.2
    (cons (Fin.ofNat 256 q.1) next.1,next.2)

theorem updateExact (d : Fin k) (a : Byte) (hk : k ≤ 512) :
    update d.val k a.val = ((d.val+k*a.val)%256,(d.val+k*a.val)/256) := by
  have bound := carryBound a d hk
  have hm : mul32 k a.val = k*a.val := Nat.mod_eq_of_lt (by omega)
  have ha : add32 d.val (k*a.val) = d.val+k*a.val := Nat.mod_eq_of_lt (by omega)
  simp only [update,hm,ha,Nat.shiftRight_eq_div_pow]

theorem bytesExact (a : Bytes b) (d : Fin k) (hk : k ≤ 512) :
    bytes k a d.val = ((multiply d a).1,(multiply d a).2.val) := by
  induction b generalizing d with
  | zero => rfl
  | succ b ih =>
    let c : Fin k := ⟨(d.val+k*(a 0).val)/256,
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr (nextCarry _ _)⟩
    have step := ih (tail a) c
    dsimp only [c] at step
    rw [bytes,updateExact d _ hk,multiply]
    dsimp only
    rw [step]
    simp only [Fin.ofNat,Nat.mod_mod]

def valid (h w : Nat) (z : Int) := z ≠ 0 ∧ z.natAbs ≤ w*h
instance (h w : Nat) (z : Int) : Decidable (valid h w z) :=
  inferInstanceAs (Decidable (z ≠ 0 ∧ z.natAbs ≤ w*h))

theorem magExact (z : Int) (hz : z.natAbs < 2147483648) : magnitude z = z.natAbs := by
  simp only [magnitude,decide_eq_true_eq,u32]
  split <;> omega

theorem testExact (z : Int) (hz : z.natAbs < 2147483648) (bound : w*h < 4294967296) :
    reject (magnitude z) (2*h) w = false ↔ valid h w z := by
  have prod : mul32 h w = w*h := by
    rw [mul32,Nat.mul_comm,Nat.mod_eq_of_lt bound]
  simp only [reject,magExact z hz,Nat.mul_div_cancel_left _ (by decide : 0 < 2),prod,
    Bool.or_eq_false_iff,Bool.not_eq_false',decide_eq_true_eq,decide_eq_false_iff_not,valid]
  omega

theorem digitExact (z : Int) (hz : z.natAbs < 2147483648) (hw : 0 < w)
    (hk : 2*h ≤ 512) (ok : valid h w z) :
    firstCarry z (magnitude z) (2*h) w = carry h w z := by
  have lt := (carryLaw hw ok).1
  have nz := ok.1
  have hp : 1 ≤ h := Nat.le_trans (Nat.succ_pos _) lt
  simp only [firstCarry,carry,magExact z hz,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    subExact (x := z.natAbs) (y := 1) (by omega) (by omega),decide_eq_true_eq]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [subExact (x := h) (y := 1) (by omega) hp,subExact (by omega) (by omega)]

/-- Five conditional sites in source order. An early exit leaves a prefix. -/
inductive Decision
  | negative (yes : Bool)
  | zero (yes : Bool)
  | outside (yes : Bool)
  | positive (yes : Bool)
  | overflow (yes : Bool)
  deriving DecidableEq

abbrev Result (b : Nat) := Option (Bytes b) × List Decision

def step (k w : Nat) (z : Int) (a : Bytes b) : Result b :=
  let m := magnitude z
  let pre : List Decision := [.negative (decide (z < 0)), .zero (decide (m = 0))]
  if reject m k w then
    (none, if m = 0 then pre else pre ++ [.outside true])
  else
    let out := bytes k a (firstCarry z m k w)
    (if out.2 = 0 then some out.1 else none,
      pre ++ [.outside false, .positive (decide (z > 0)), .overflow (decide (out.2 ≠ 0))])

def scan (b k w : Nat) : {n : Nat} → (Fin n → Int) → Result b
  | 0, _ => (some (fun _ => 0),[])
  | _+1, z =>
    let r := scan b k w (fun i => z i.succ)
    match r.1 with
    | none => (none,r.2)
    | some a =>
      let q := step k w (z 0) a
      (q.1,r.2 ++ q.2)

def digits (i : ProfileId) (w : Nat) (z : Fin n → Int) : Fin n → Fin (Wire.radix i) :=
  fun j => ⟨carry (halfRadix i) w (z j) % Wire.radix i,Nat.mod_lt _ (radixPos i)⟩

theorem single (i : ProfileId) (z : Int) (hz : z.natAbs < 2147483648)
    (hw : 0 < w) (bound : w*halfRadix i < 4294967296) (a : Bytes b) :
    (step (Wire.radix i) w z a).1 =
      if valid (halfRadix i) w z then
        let d : Fin (Wire.radix i) := ⟨carry (halfRadix i) w z % Wire.radix i,Nat.mod_lt _ (radixPos i)⟩
        let q := multiply d a
        if q.2.val = 0 then some q.1 else none
      else none := by
  have t := testExact z hz bound
  by_cases good : valid (halfRadix i) w z
  · let d : Fin (Wire.radix i) := ⟨carry (halfRadix i) w z % Wire.radix i,Nat.mod_lt _ (radixPos i)⟩
    have eq : firstCarry z (magnitude z) (Wire.radix i) w = d.val :=
      (digitExact z hz hw (widthCap i) good).trans (Nat.mod_eq_of_lt (carryLaw hw good).2.1).symm
    have no : reject (magnitude z) (Wire.radix i) w = false := t.mpr good
    rw [if_pos good,step]
    simp only [no,Bool.false_eq_true,if_false,eq,bytesExact a d (widthCap i)]
    rfl
  · have yes : reject (magnitude z) (Wire.radix i) w = true :=
      by cases e : reject (magnitude z) (Wire.radix i) w with
         | false => exact False.elim (good (t.mp e))
         | true => rfl
    simp only [step,yes,if_true,if_neg good]

theorem scanExact (b : Nat) (i : ProfileId) (hw : 0 < w)
    (bound : w*halfRadix i < 4294967296) (z : Fin n → Int)
    (hz : ∀ j, (z j).natAbs < 2147483648) :
    (scan b (Wire.radix i) w z).1 = Radix.run b i w z := by
  unfold Radix.run
  change _ = if ∀ j, valid (halfRadix i) w (z j) then decode b (digits i w z) else none
  induction n with
  | zero =>
    rw [if_pos (fun j => Fin.elim0 j)]
    rfl
  | succ n ih =>
    let zs : Fin n → Int := fun j => z j.succ
    have recEq := ih zs (fun j => hz j.succ)
    have allok : (∀ j, valid (halfRadix i) w (z j)) ↔
        valid (halfRadix i) w (z 0) ∧ ∀ j, valid (halfRadix i) w (zs j) :=
      Fin.forall_fin_succ
    rw [scan,decode]
    simp only [allok]
    have tails : tail (digits i w z) = digits i w zs := rfl
    rw [recEq,tails]
    by_cases ok : ∀ j, valid (halfRadix i) w (zs j)
    · simp [ok]
      cases e : decode b (digits i w zs) with
      | none => simp
      | some a =>
        exact single i _ (hz 0) hw bound a
    · simp [ok]

#print axioms updateExact
#print axioms bytesExact
#print axioms magExact
#print axioms testExact
#print axioms digitExact
#print axioms scanExact
end LatticePost.Reference.CSource.Recovery
