import RecoveryScan

/-! The five decoder decisions on every successful path are a function
    of the public profile and decoded bytes. No equality of the two
    signatures or of their response magnitudes is assumed. -/
namespace LatticePost.Reference.CSource.Recovery
open Radix
open Seeded (Bytes)
open Wire (ProfileId)
open Wide (halfRadix)
variable {n w b : Nat}

def decisions (h d : Nat) : List Decision :=
  [.negative (decide (d < h)), .zero false, .outside false,
    .positive (decide (h ≤ d)), .overflow false]

def transcript (i : ProfileId) :
    {n : Nat} → (Fin n → Fin (Wire.radix i)) → List Decision
  | 0, _ => []
  | _+1, ds => transcript i (tail ds) ++ decisions (halfRadix i) (ds 0).val

theorem stepPublic (i : ProfileId) (z : Int) (hz : z.natAbs < 2147483648)
    (hw : 0 < w) (bound : w*halfRadix i < 4294967296) (a out : Bytes b)
    (ok : (step (Wire.radix i) w z a).1 = some out) :
    (step (Wire.radix i) w z a).2 =
      decisions (halfRadix i) (carry (halfRadix i) w z % Wire.radix i) := by
  have test : reject (magnitude z) (Wire.radix i) w = false := by
    cases e : reject (magnitude z) (Wire.radix i) w <;> simp_all only [step,if_true,
      reduceCtorEq]
  have good := (testExact z hz bound).mp test
  have nz := good.1
  obtain ⟨lt,small,_⟩ := carryLaw hw good
  have neg : carry (halfRadix i) w z < halfRadix i ↔ z < 0 := by
    dsimp only [carry]
    have nn := Nat.zero_le ((z.natAbs - 1) / w)
    split <;> omega
  have pos : halfRadix i ≤ carry (halfRadix i) w z ↔ z > 0 := by omega
  simp only [step,test,Bool.false_eq_true,if_false] at ok ⊢
  split at ok
  · rename_i finish
    have nonzero : magnitude z ≠ 0 := by rw [magExact z hz]; omega
    simp [decisions,Nat.mod_eq_of_lt (show carry (halfRadix i) w z < Wire.radix i from small),
      neg,pos,nonzero,finish]
  · contradiction

theorem traceDigits (i : ProfileId) (hw : 0 < w) (bound : w*halfRadix i < 4294967296)
    (z : Fin n → Int) (hz : ∀ j, (z j).natAbs < 2147483648) (a : Bytes b)
    (ok : (scan b (Wire.radix i) w z).1 = some a) :
    (scan b (Wire.radix i) w z).2 = transcript i (digits i w z) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    let zs : Fin n → Int := fun j => z j.succ
    rw [scan] at ok ⊢
    cases e : (scan b (Wire.radix i) w zs).1 with
    | none => rw [e] at ok; contradiction
    | some prev =>
      rw [e] at ok
      rw [transcript]
      dsimp only
      rw [ih zs (fun j => hz j.succ) prev e, stepPublic i _ (hz 0) hw bound prev a ok]
      rfl

def publicTrace (i : ProfileId) (n : Nat) (a : Bytes b) :=
  transcript i (Wire.emit (Wire.radix i) (Wire.radixPos i) n (Wire.value a))

theorem scanPublic (i : ProfileId) (hw : 0 < w) (bound : w*halfRadix i < 4294967296)
    (z : Fin n → Int) (hz : ∀ j, (z j).natAbs < 2147483648) (a : Bytes b)
    (ok : (scan b (Wire.radix i) w z).1 = some a) :
    (scan b (Wire.radix i) w z).2 = publicTrace i n a := by
  rw [traceDigits i hw bound z hz a ok,publicTrace]
  rw [scanExact b i hw bound z hz,Radix.run] at ok
  split at ok
  · change decode b (digits i w z) = some a at ok
    rw [decodeLaw b (Wire.radixPos i)] at ok
    split at ok
    · rename_i fits
      rw [← Option.some.inj ok,Wire.readEmit _ _ fits,Wire.emitRead]
    · contradiction
  · contradiction

#print axioms stepPublic
#print axioms traceDigits
#print axioms scanPublic
end LatticePost.Reference.CSource.Recovery
