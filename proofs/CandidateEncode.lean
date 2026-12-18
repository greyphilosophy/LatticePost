import CandidateSource
import RecoveryPath

/-! Work backwards from the branch just before recovery. The encoder
    runs once per request, before all attempts. Its division expressions
    come from the matched C body. -/
namespace LatticePost.Reference.CSource.Candidate
open Wire (ProfileId)
open Recovery (Mode capacity layout span)
open Stream (Byte)
open Seeded (Bytes)
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
variable {k b n : Nat}

theorem divideWord (d : Fin k) (byte : Byte) (small : k ≤ 512) :
    Source.divide k d.val byte.val =
      ((256*d.val + byte.val)/k, (256*d.val + byte.val)%k) := by
  have bound := Radix.numeratorBound d byte small
  have product : CValue.mul32 256 d.val = 256*d.val := Nat.mod_eq_of_lt (by omega)
  have sum : CValue.add32 (256*d.val) byte.val = 256*d.val+byte.val :=
    Nat.mod_eq_of_lt (by omega)
  have q : (256*d.val + byte.val)/k < 256 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (Radix.numerator d byte)
  rw [Source.divide,product,sum,Nat.mod_eq_of_lt q]

/-- Visit the highest byte first. -/
def divide (k : Nat) : {b : Nat} → Bytes b → Bytes b × Nat
  | 0, a => (a,0)
  | _+1, a =>
    let r := divide k (Radix.tail a)
    let x := Source.divide k r.2 (a 0).val
    (Radix.cons (Fin.ofNat 256 x.1) r.1,x.2)

theorem divideEq (pos : 0 < k) (small : k ≤ 512) (a : Bytes b) :
    divide k a = ((Radix.divide pos a).1,(Radix.divide pos a).2.val) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [divide,ih,Radix.divide]
    dsimp only
    rw [divideWord _ _ small]
    have q := (Nat.div_lt_iff_lt_mul pos).mpr
      (Radix.numerator (Radix.divide pos (Radix.tail a)).2 (a 0))
    simp only [Fin.ofNat,Nat.mod_eq_of_lt q]

def encode (k : Nat) (w : Int) (a : Bytes b) : (n : Nat) → Bytes b × (Fin n → Int)
  | 0 => (a,fun j => Fin.elim0 j)
  | n+1 =>
    let step := divide k a
    let rest := encode k w step.1 n
    (rest.1,fun j => Fin.cases (Source.lower k step.2 w) rest.2 j)

theorem encodeEq (pos : 0 < k) (small : k ≤ 512) (w : Int) (a : Bytes b) (n : Nat) :
    encode k w a n = ((Radix.encode pos a n).1,
      fun j => Source.lower k ((Radix.encode pos a n).2 j).val w) := by
  induction n generalizing a with
  | zero =>
    refine Prod.ext rfl ?_
    funext j
    exact Fin.elim0 j
  | succ n ih =>
    rw [encode,divideEq pos small,ih,Radix.encode]
    refine Prod.ext rfl ?_
    funext j
    cases j using Fin.cases <;> rfl

def prepare (m : Mode) (i : ProfileId) (a : Bytes (capacity m i)) :=
  encode (radix (Wire.code i).val) (Recovery.width m (Wire.code i).val) a (layout m).count

theorem expression (i : ProfileId) (d : Fin (Wire.radix i)) (w : Nat) :
    Source.lower (Wire.radix i) d.val w =
      let u := (d.val : Int) - Wide.halfRadix i
      u * w + if u ≥ 0 then 1 else 0 := by
  simp [Source.lower,CValue.flag,Wire.radix]

theorem prepareEq (m : Mode) (i : ProfileId) (a : Bytes (capacity m i)) :
    prepare m i a =
      ((Radix.encode (Wire.radixPos i) a (layout m).count).1,
        fun j => Source.lower (Wire.radix i)
          ((Radix.encode (Wire.radixPos i) a (layout m).count).2 j).val (span m i)) := by
  have eq : radix (Wire.code i).val = Wire.radix i := by
    rw [(tagTable _).1,Wire.profileCode]; rfl
  have width : Recovery.width m (Wire.code i).val = (span m i : Int) := by
    cases m
    · exact (recognized i).2.2.1
    · exact (recognized i).2.2.2
  rw [prepare,eq,width,encodeEq (Wire.radixPos i) (Radix.widthCap i)]

theorem prepare44 (i : ProfileId) (a : Bytes (Codec44.capacity i)) :
    (∀ j, ((prepare .small i a).1 j).val = 0) ∧
      (prepare .small i a).2 = Sign44.lower i a := by
  rw [prepareEq]
  refine ⟨(Radix.encode44 i a).1,?_⟩
  funext j
  exact (expression i _ (span .small i)).trans (congrFun (Sign44.Packed.maskBaseEq i a) j)

theorem prepare65 (p : Wire.Payload) :
    (∀ j, ((prepare .large p.idx p.data).1 j).val = 0) ∧
      (prepare .large p.idx p.data).2 = Reference.Mode65.lower p := by
  rw [prepareEq]
  refine ⟨(Radix.encode65 p).1,?_⟩
  funext j
  exact (expression p.idx _ (span .large p.idx)).trans (congrFun (Reference.Mode65.maskBaseEq p) j)

/-- Compute all digits by positional value for executable comparisons.
    The zero quotient follows from the capacity theorem in each mode. -/
def direct (m : Mode) (i : ProfileId) (a : Bytes (capacity m i)) :
    Bytes (capacity m i) × (Fin (layout m).count → Int) :=
  let values := Wire.emit (Wire.radix i) (Wire.radixPos i) (layout m).count (Wire.value a)
  (fun _ => 0, fun j => Source.lower (Wire.radix i) (values j).val (span m i))

@[csimp] theorem directEq : prepare = direct := by
  funext m i a
  rw [prepareEq,direct,(Radix.encodeLaw _ _ _).2]
  refine Prod.ext ?_ rfl
  funext j
  apply Fin.ext
  cases m with
  | small => exact (Radix.encode44 i a).1 j
  | large => exact (Radix.encode65 ⟨i,a⟩).1 j

#print axioms directEq
#print axioms divideWord
#print axioms divideEq
#print axioms encodeEq
#print axioms prepare44
#print axioms prepare65
end LatticePost.Reference.CSource.Candidate
