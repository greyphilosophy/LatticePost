import WireComparison

/-! The 20-bit response field and payload recovery across all 33 profiles. -/
namespace LatticePost.Wire
open Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

abbrev Response := Vec 1280
def fields (z : Response) : Tuple 1280 1048576 :=
  fun i => Fin.ofNat 1048576 (524288 - z i).toNat

def packZ (z : Response) := octets 3200 (fields z)

def unpackZ (data : Bytes 3200) : Response :=
  let v := emit 1048576 (by decide) 1280 (value data)
  fun i => 524288 - (v i).val

theorem fieldWidth : (1048576 : Nat)^1280 = 256^3200 := by decide +kernel

theorem zRound (z : Response) (bound : Forgery.ResponseBound z) : unpackZ (packZ z) = z := by
  have eq := packRound (fields z) (by decide) (Nat.le_of_eq fieldWidth)
  unfold unpackZ packZ
  rw [eq]
  funext i
  have := bound i
  simp only [fields,Fin.ofNat]
  omega

theorem zBytes (xs : Bytes 3200) : packZ (unpackZ xs) = xs := by
  have eq : fields (unpackZ xs) = emit 1048576 (by decide) 1280 (value xs) := by
    funext i
    apply Fin.ext
    have h := (emit 1048576 (by decide) 1280 (value xs) i).isLt
    simp only [unpackZ,fields,Fin.ofNat]
    omega
  rw [packZ,eq,octets,readEmit,emitRead]
  rw [fieldWidth]; exact valueBound _

/-- C's inverse uses the zero-based magnitude bin on each side of zero. -/
def indexOf (h w z : Int) :=
  if 0 < z then h + (z-1)/w else h - 1 - (-z-1)/w

theorem locate (j h w z : Int) (hw : 0 < w)
    (bounds : let u := j-h
              let low := u*w + if u ≥ 0 then 1 else 0
              low ≤ z ∧ z < low+w) :
    z ≠ 0 ∧ indexOf h w z = j := by
  dsimp only at bounds
  by_cases a : j-h ≥ 0
  · rw [if_pos a] at bounds
    have := Int.mul_nonneg a (Int.le_of_lt hw)
    have pos : 0 < z := by omega
    have eq : (z-1)/w = j-h := (Int.ediv_eq_iff_of_pos hw).mpr (by omega)
    rw [indexOf,if_pos pos,eq]; omega
  · rw [if_neg a] at bounds
    have b := Int.mul_le_mul_of_nonneg_right (show j-h ≤ -1 by omega) (Int.le_of_lt hw)
    rw [Int.neg_mul,Int.one_mul] at b
    have eq : (-z-1)/w = -(j-h)-1 := by
      rw [Int.ediv_eq_iff_of_pos hw,Int.sub_mul,Int.one_mul,Int.neg_mul]
      omega
    rw [indexOf,if_neg (by omega),eq]; omega

def candidateFrame (i : ProfileId) (z : Response) : Frame :=
  ⟨i,fun k => ⟨(indexOf (Wide.halfRadix i) (Wide.width i) (z k)).toNat % radix i,
    Nat.mod_lt _ (radixPos i)⟩⟩

def inside (m : Frame) (z : Response) :=
  ∀ j, lo m j ≤ z j ∧ z j < lo m j + (Wide.width m.idx : Int)

def recoverZ (i : ProfileId) (z : Response) : Option Payload :=
  let m := candidateFrame i z
  if ∀ j, lo m j ≤ z j ∧ z j < lo m j + (Wide.width i : Int) then recover m else none

theorem frameOfBox (m : Frame) (z : Response) (hz : inside m z) :
    candidateFrame m.idx z = m := by
  have hw : (0 : Int) < Wide.width m.idx := by have := (Wide.sizes m.idx).1; omega
  have same (j : Fin 1280) :=
    (locate (m.word j).val (Wide.halfRadix m.idx) (Wide.width m.idx) (z j) hw (hz j)).2
  cases m with
  | mk i word =>
    unfold candidateFrame
    congr 1
    funext j
    apply Fin.ext
    have eq := same j
    simp only at eq ⊢
    rw [eq,Int.toNat_natCast,radix,Nat.mod_eq_of_lt (word j).isLt]

theorem recoverIff (i : ProfileId) (z : Response) (p : Payload) :
    recoverZ i z = some p ↔ p.idx = i ∧ inside (asFrame p) z := by
  constructor
  · intro h
    unfold recoverZ at h
    dsimp only at h
    split at h
    · rename_i ok
      have eq := (accepted _ _).mp h
      exact ⟨congrArg Frame.idx eq,by rw [eq]; exact ok⟩
    · cases h
  · rintro ⟨rfl,h⟩
    have eq : candidateFrame p.idx z = asFrame p := frameOfBox (asFrame p) z h
    simp only [recoverZ,eq,payloadRound]
    exact if_pos h

theorem uniquePayload (p q : Payload) (z : Response) (same : p.idx = q.idx)
    (hp : inside (asFrame p) z) (hq : inside (asFrame q) z) : p = q := by
  exact Option.some.inj (((recoverIff q.idx z p).mpr ⟨same,hp⟩).symm.trans
    ((recoverIff q.idx z q).mpr ⟨rfl,hq⟩))

#print axioms fieldWidth
#print axioms zRound
#print axioms zBytes
#print axioms locate
#print axioms frameOfBox
#print axioms recoverIff
#print axioms uniquePayload
end
end LatticePost.Wire
