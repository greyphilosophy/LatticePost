import CandidateEncode

/-! A projection of finish_trial for proving recovery before verification.
    Let the seed, residual rejection flags and trailing hint bytes vary
    arbitrarily. Even a completely different arithmetic producer must pass
    both guards for every response coefficient to reach the public check. -/
namespace LatticePost.Reference.CSource.Candidate
open Recovery (Mode layout capacity span Buffer)
open Wire (ProfileId)
open Stream (Byte)
open Seeded (Bytes)

abbrev Vector (m : Mode) := Fin (layout m).count → Int

def limit : Mode → Int
  | .small => 130993
  | .large => 524091

def guards : Mode → Int → Int → Int → Bool × Bool
  | .small => Source.check44
  | .large => Source.check65

def field : Mode → Int → Nat
  | .small => Source.field44
  | .large => Source.field65

def responseBytes (m : Mode) := (layout m).count * (layout m).bits / 8
def hintBytes (m : Mode) := (layout m).signatureBytes - ((layout m).seed + responseBytes m)

/-- `raw` is the range established at the C call of finish_trial.
    `other` abstracts all subsequent OR operands. `full` is the conjunction
    of buffer-completion bits. Fatal failures before finishing are separate. -/
structure Trial (m : Mode) where
  z : Vector m
  raw : ∀ j, -2*8380417 ≤ z j ∧ z j ≤ 2*8380417
  seed : Bytes (layout m).seed
  hints : Bytes (hintBytes m)
  other : List Bool
  full : Bool

def failures (m : Mode) (lo z : Vector m) (w : Nat) :=
  (List.ofFn (fun j => guards m (z j) (lo j) w)).flatMap (fun g => [g.1,g.2])

/-- Model the bitwise OR, including both guard evaluations. -/
def accumulate (initial : Bool) (flags : List Bool) := flags.foldl (· || ·) initial

theorem orBits (a b : Bool) : a.toNat ||| b.toNat = (a || b).toNat := by
  cases a <;> cases b <;> rfl

theorem noFailure (a : Bool) (flags : List Bool) :
    accumulate a flags = false ↔ a = false ∧ ∀ flag ∈ flags, flag = false := by
  unfold accumulate
  induction flags generalizing a with
  | nil => simp
  | cons h t ih => simp [ih,Bool.or_eq_false_iff,and_assoc]

def bad (m : Mode) (lo : Vector m) (w : Nat) (t : Trial m) :=
  accumulate false (failures m lo t.z w ++ t.other)

def good (m : Mode) (lo : Vector m) (w : Nat) (t : Trial m) :=
  !(bad m lo w t)

def attempt (m : Mode) (lo : Vector m) (w : Nat) (t : Trial m) : Int :=
  if t.full then (good m lo w t).toNat else -2

theorem reached (m : Mode) (lo : Vector m) (w : Nat) (t : Trial m) :
    attempt m lo w t = 1 ↔ t.full = true ∧ bad m lo w t = false := by
  cases h : t.full <;> cases g : bad m lo w t <;> simp [attempt,good,h,g]

theorem everyGuard (m : Mode) (lo : Vector m) (w : Nat) (t : Trial m)
    (ok : attempt m lo w t = 1) (j : Fin (layout m).count) :
    guards m (t.z j) (lo j) w = (false,false) := by
  have passed := ((noFailure _ _).mp (((reached _ _ _ _).mp ok).2)).2
  let g := guards m (t.z j) (lo j) w
  have h : ∀ x ∈ [g.1,g.2], x = false := by
    intro x mem
    apply passed
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨g,List.mem_ofFn.mpr ⟨j,rfl⟩,mem⟩)
  exact Prod.ext (h g.1 (by simp)) (h g.2 (by simp))

theorem guardLaw (m : Mode) (z lo : Int) (w : Nat)
    (raw : -2*8380417 ≤ z ∧ z ≤ 2*8380417)
    (low : -8380417 ≤ lo ∧ lo ≤ 8380417)
    (width : 1 ≤ w ∧ w ≤ 524091) :
    guards m z lo w = (false,false) ↔
    (lo ≤ z ∧ z < lo+w) ∧ (-limit m ≤ z ∧ z ≤ limit m) := by
  cases m <;> simp [guards,Source.check44,Source.check65,CValue.u32,CValue.mul32,limit] <;> omega

theorem inRange (m : Mode) (i : ProfileId) (msg : Bytes (capacity m i)) (t : Trial m)
    (ok : attempt m (prepare m i msg).2 (span m i) t = 1) (j : Fin (layout m).count) :
    let lo := (prepare m i msg).2 j
    (lo ≤ t.z j ∧ t.z j < lo + span m i) ∧ (-limit m ≤ t.z j ∧ t.z j ≤ limit m) := by
  have width : 1 ≤ span m i ∧ span m i ≤ 524091 := by
    clear ok t msg
    cases m <;> revert i <;> decide +kernel
  have low : -8380417 ≤ (prepare m i msg).2 j ∧ (prepare m i msg).2 j ≤ 8380417 := by
    cases m with
    | small =>
      rw [(prepare44 i msg).2]
      have := Reference.lowerBound i msg j
      omega
    | large =>
      have eq : (prepare .large i msg).2 = Reference.Mode65.lower ⟨i,msg⟩ :=
        (prepare65 ⟨i,msg⟩).2
      rw [eq]
      have := Reference.Mode65.lowerBound ⟨i,msg⟩ j
      omega
  exact (guardLaw _ _ _ _ (t.raw j) low width).mp (everyGuard _ _ _ _ ok j)

def masked (ok : Bool) (byte : Byte) : Byte :=
  Fin.ofNat 256 (byte.val &&& Source.mask ok.toNat)

theorem maskEq (ok : Bool) (byte : Byte) :
    masked ok byte = if ok then byte else 0 := by
  cases ok with
  | false =>
    change Fin.ofNat 256 (byte.val &&& 0) = (0 : Byte)
    rw [Nat.and_zero]; rfl
  | true =>
    change Fin.ofNat 256 (byte.val &&& 255) = byte
    rw [Nat.and_two_pow_sub_one_of_lt_two_pow (n := 8) byte.isLt]
    exact Fin.ext (Nat.mod_eq_of_lt byte.isLt)

def packed (m : Mode) (z : Vector m) : Bytes (responseBytes m) :=
  Bits.pack (bits := (layout m).bits) _ (n := (layout m).count)
    (fun j => Fin.ofNat _ (field m (z j)))

def suffix (m : Mode) (t : Trial m) :=
  List.ofFn (packed m t.z) ++ List.ofFn t.hints

/-- Collect the field integer once for the entire comparison. The proof
    covers the written response before applying the final byte mask. -/
def suffixValue (m : Mode) (t : Trial m) :=
  let fields := fun j : Fin (layout m).count =>
    Fin.ofNat (2^(layout m).bits) (field m (t.z j))
  let v := Wire.value fields
  List.ofFn (Wire.emit 256 (by decide) (responseBytes m) v) ++ List.ofFn t.hints

@[csimp] theorem useSuffixValue : suffix = suffixValue := by
  funext m t
  have allowed : Bits.supported (layout m).bits := by
    cases m <;> unfold Bits.supported <;> decide
  rw [suffix,packed,Bits.packEq allowed]
  rfl

#print axioms useSuffixValue

def packet (m : Mode) (i : ProfileId) (msg : Bytes (capacity m i)) (t : Trial m) :=
  List.ofFn t.seed ++
    (suffix m t).map (masked (good m (prepare m i msg).2 (span m i) t))

theorem unchanged (m : Mode) (i : ProfileId) (msg : Bytes (capacity m i)) (t : Trial m)
    (ok : attempt m (prepare m i msg).2 (span m i) t = 1) :
    packet m i msg t = List.ofFn t.seed ++ suffix m t := by
  have val := ((reached _ _ _ _).mp ok).2
  simp [packet,good,val,funext (maskEq true)]

theorem packetLength (m : Mode) (i : ProfileId) (msg : Bytes (capacity m i)) (t : Trial m) :
    (packet m i msg t).length = (layout m).signatureBytes := by
  simp only [packet,suffix,List.length_append,List.length_ofFn,List.length_map]
  cases m <;> rfl

#print axioms orBits
#print axioms noFailure
#print axioms reached
#print axioms everyGuard
#print axioms guardLaw
#print axioms inRange
#print axioms maskEq
#print axioms unchanged
#print axioms packetLength
end LatticePost.Reference.CSource.Candidate
