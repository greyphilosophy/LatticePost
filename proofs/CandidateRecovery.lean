import CandidateFinish

/-! Recover the requested bytes before any provider decision. A successful
    attempt is sufficient. No signing history, sent report, valid hints,
    signature verification or cryptographic assumptions are needed. -/
namespace LatticePost.Reference.CSource.Candidate
open Recovery (Mode layout capacity span Buffer Guarantee)
open Wire (ProfileId)
open Seeded (Bytes)
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def Reaches (m : Mode) (i : ProfileId) (a : Bytes (capacity m i)) (t : Trial m) :=
  attempt m (prepare m i a).2 (span m i) t = 1

theorem packed44 (z : Vector .small) (range : ∀ j, -130993 ≤ z j ∧ z j ≤ 130993) :
    packed .small z = Codec44.pack z := by
  have eq : (fun j => Fin.ofNat 262144 (field .small (z j))) = Codec44.fields z := by
    funext j
    have fits : 0 ≤ 131072 - z j ∧ 131072 - z j < 4294967296 := by
      have := range j
      omega
    have u : field .small (z j) = (131072 - z j).toNat :=
      by simpa only [Int.toNat_natCast] using congrArg Int.toNat (CValue.castExact fits)
    rw [u]; rfl
  change Bits.pack (bits := 18) 2304 (fun j => Fin.ofNat 262144 (field .small (z j))) = _
  rw [eq,Bits.packEq (by unfold Bits.supported; decide)]; rfl

theorem packed65 (z : Vector .large) (range : ∀ j, -524091 ≤ z j ∧ z j ≤ 524091) :
    packed .large z = Wire.packZ z := by
  have eq : (fun j => Fin.ofNat 1048576 (field .large (z j))) = Wire.fields z := by
    funext j
    have fits : 0 ≤ 524288 - z j ∧ 524288 - z j < 4294967296 := by
      have := range j
      omega
    have u : field .large (z j) = (524288 - z j).toNat :=
      by simpa only [Int.toNat_natCast] using congrArg Int.toNat (CValue.castExact fits)
    rw [u]; rfl
  change Bits.pack (bits := 20) 3200 (fun j => Fin.ofNat 1048576 (field .large (z j))) = _
  rw [eq,Bits.packEq (by unfold Bits.supported; decide)]; rfl

theorem window (m : Mode) (i : ProfileId) (a : Bytes (capacity m i)) (t : Trial m)
    (ok : Reaches m i a t) :
    Wire.front (responseBytes m) ((packet m i a t).drop (layout m).seed) =
      packed m t.z := by
  rw [unchanged _ _ _ _ ok,suffix,Wire.afterPrefix,Wire.readPrefix]

theorem decoded44 (i : ProfileId) (a : Bytes (Codec44.capacity i)) (t : Trial .small)
    (ok : Reaches .small i a t) :
    (Recovery.decode .small i (packet .small i a t)).1 = some a := by
  have range (j : Fin 1024) := inRange _ _ _ _ ok j
  have box : Codec44.inside i a t.z := by
    intro j
    have h := (range j).1
    rw [(prepare44 i a).2] at h
    exact h
  have fields := (window _ _ _ _ ok).trans (packed44 t.z (fun j => (range j).2))
  rw [Recovery.decode44]
  exact (congrArg (Codec44.recover i) fields).trans (Codec44.recovery _ _ _ box)

theorem decoded65 (p : Wire.Payload) (t : Trial .large)
    (ok : Reaches .large p.idx p.data t) :
    (Recovery.decode .large p.idx (packet .large p.idx p.data t)).1 = some p.data := by
  have range (j : Fin 1280) := inRange _ _ _ _ ok j
  have box : Wire.inside (Wire.asFrame p) t.z := by
    intro j
    have h := (range j).1
    rw [(prepare65 p).2] at h
    exact h
  have bound : Forgery.ResponseBound t.z := fun j => (range j).2
  have fields : Wire.front 3200 ((packet .large p.idx p.data t).drop 48) = Wire.packZ t.z :=
    (window _ _ _ _ ok).trans (packed65 t.z bound)
  have h := Recovery.decode65 p.idx (packet .large p.idx p.data t)
  rw [fields,Wire.zRound t.z bound,(Wire.recoverIff _ _ _).mpr ⟨rfl,box⟩] at h
  cases p with
  | mk i a =>
    cases d : (Recovery.decode .large i (packet .large i a t)).1 with
    | none => rw [d] at h; contradiction
    | some b =>
      rw [d] at h
      simpa using h

theorem decoded (m : Mode) (i : ProfileId) (a : Bytes (capacity m i)) (t : Trial m)
    (ok : Reaches m i a t) :
    (Recovery.decode m i (packet m i a t)).1 = some a := by
  cases m with
  | small => exact decoded44 i a t ok
  | large => exact decoded65 ⟨i,a⟩ t ok

theorem beforeVerification (m : Mode) (i : ProfileId) (a : Bytes (capacity m i))
    (pk : Buffer) (len : pk.length = (layout m).publicBytes) (t : Trial m)
    (ok : Reaches m i a t) : Guarantee m i pk (packet m i a t) a :=
  Recovery.guarantee m i _ _ len (packetLength _ _ _ _) a (decoded m i a t ok)

open Recovery in
theorem publicDecisions (m : Mode) (i : ProfileId) (a : Bytes (capacity m i))
    (pk : Buffer) (len : pk.length = (layout m).publicBytes)
    (t : Trial m) (ok : Reaches m i a t) (e : Provider) :
    (Control.call m e i pk (packet m i a t)).decisions =
      publicTrace i (layout m).count a := by
  rw [Control.call,Control.refinement,← request]
  exact (beforeVerification _ _ _ _ len t ok).decisions e

#print axioms packed44
#print axioms packed65
#print axioms window
#print axioms decoded44
#print axioms decoded65
#print axioms decoded
#print axioms beforeVerification
#print axioms publicDecisions
end LatticePost.Reference.CSource.Candidate
