import WriterSequence
import CandidateRecovery
import Packed65

/-! Instantiate both callers. Field indices and sizes come from the two
    translation units. Only the destination interval must start at zero. -/
namespace LatticePost.Reference.CSource.Writer
open Recovery (Mode layout capacity Buffer)
open Candidate (Trial Vector responseBytes Reaches)
open CValue

/-- The nested commitment loop visits every index exactly once, in order. -/
def grid (rows cols : Nat) :=
  (List.range rows).flatMap fun r => (List.range cols).map fun c => add32 (mul32 cols r) c

theorem gridEq (rows cols : Nat) (fit : cols*rows < 2^32) :
    grid rows cols = List.range (cols*rows) := by
  induction rows with
  | zero => simp [grid]
  | succ r ih =>
    rw [Nat.mul_succ] at fit
    rw [grid,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      ← grid,ih (by omega),Nat.mul_succ,List.range_add]
    congr 1
    apply List.map_congr_left
    intro c hc
    have := List.mem_range.mp hc
    rw [add32,mul32,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem commitmentOrder :
    grid M44.K M44.N = List.range M44.W ∧ grid M65.K M65.N = List.range M65.W :=
  ⟨gridEq _ _ (by decide), gridEq _ _ (by decide)⟩

/-- Includes both the access bound and preservation of every surrounding byte.
    There is no zero precondition on the seed, digest or hint area. -/
def Correct (base n bits b : Nat) : Prop :=
  ∀ (xs ys : Fin n → Nat) (a d : Memory),
    let result := execute base bits xs 0 a
    result.2 = (execute base bits ys 0 d).2 ∧
    (∀ k, k ∈ result.2 → base ≤ k ∧ k < base+b) ∧
    (∀ k, k < base ∨ base+b ≤ k → result.1 k = a k) ∧
    (cleared base b a → slice base b result.1 = Wire.octets b (digits bits xs))

theorem correct (base n bits b : Nat) (ok : Bits.supported bits)
    (fits : n*bits = 8*b) (small : 8*b < 2^32) : Correct base n bits b := by
  intro xs ys a d
  have bound := access (i := 0) ok (by simp only [Nat.zero_add,fits,Nat.le_refl]) small base xs a
  refine ⟨locations ..,fun k => (bound k).1,fun k => (bound k).2,?_⟩
  intro zero
  rw [encode ok (by rwa [fits]) _ _ _ _ zero,Bits.packEq ok]

theorem bothModes :
    Correct M44.SEED M44.Z M44.Z_BITS M44.Z_BYTES ∧
    Correct M65.SEED M65.Z M65.Z_BITS M65.Z_BYTES ∧
    Correct 64 M44.W M44.HIGH_BITS M44.HIGH_BYTES ∧
    Correct 64 M65.W M65.HIGH_BITS M65.HIGH_BYTES := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply correct <;> try unfold Bits.supported
  all_goals decide

def response (m : Mode) (z : Vector m) (a : Memory) :=
  slice (layout m).seed (responseBytes m)
    (execute (layout m).seed (layout m).bits (fun j => Candidate.field m (z j)) 0 a).1

theorem responseEq (m : Mode) (z : Vector m) (a : Memory)
    (zero : cleared (layout m).seed (responseBytes m) a) :
    response m z a = Candidate.packed m z := by
  apply encode (bits := (layout m).bits) (n := (layout m).count) _ _ _ _ _ _ zero
  · cases m <;> unfold Bits.supported <;> decide
  · cases m <;> decide

/-- The actual sequence of OR operations, followed by the candidate's
    suffix mask. Even a rejected attempt has a defined masked suffix. -/
def packet (m : Mode) (i : Wire.ProfileId) (msg : Seeded.Bytes (capacity m i))
    (t : Trial m) (a : Memory) :=
  List.ofFn t.seed ++ (List.ofFn (response m t.z a) ++ List.ofFn t.hints).map
    (Candidate.masked (Candidate.good m (Candidate.prepare m i msg).2 (Recovery.span m i) t))

theorem packetEq (m : Mode) (i : Wire.ProfileId) (msg : Seeded.Bytes (capacity m i))
    (t : Trial m) (a : Memory) (zero : cleared (layout m).seed (responseBytes m) a) :
    packet m i msg t a = Candidate.packet m i msg t := by
  rw [packet,responseEq _ _ _ zero]
  rfl

theorem beforeVerification (m : Mode) (i : Wire.ProfileId) (msg : Seeded.Bytes (capacity m i))
    (pk : Buffer) (len : pk.length = (layout m).publicBytes) (t : Trial m)
    (a : Memory) (zero : cleared (layout m).seed (responseBytes m) a)
    (ok : Reaches m i msg t) : Recovery.Guarantee m i pk (packet m i msg t a) msg := by
  rw [packetEq _ _ _ _ _ zero]
  exact Candidate.beforeVerification m i msg pk len t ok

theorem highBytes {n bits : Nat} (ok : Bits.supported bits) (small : n*bits < 2^32)
    (xs : PointMass.Tuple n (2^bits)) (a : Memory) (zero : cleared 64 768 a) :
    slice 64 768 (execute 64 bits (fun j => (xs j).val) 0 a).1 = Bits.pack 768 xs := by
  rw [encode ok small _ _ _ _ zero]
  have same : digits bits (fun j => (xs j).val) = xs := by
    funext j
    exact Fin.ext (Nat.mod_eq_of_lt (xs j).isLt)
  rw [same]

theorem commitment44 (src : Wire.Source) (x : Sign44.Input) (a : Memory)
    (zero : cleared 64 M44.HIGH_BYTES a) :
    let out := execute 64 M44.HIGH_BITS (fun j => (x.2 j).val) 0 a
    Stream.first M44.SEED (src (false,List.ofFn x.1 ++ List.ofFn (slice 64 M44.HIGH_BYTES out.1)))
      = Sign44.challengeHash src x := by
  have h := highBytes (bits := 6) (by unfold Bits.supported; decide) (by decide)
    (Sign44.padded x.2) a zero
  rw [← Sign44.Packed.oracleEq,Sign44.Packed.oracle,← h]
  rfl

theorem commitment65 (src : Wire.Source) (x : ClassicalGame.Input) (a : Memory)
    (zero : cleared 64 M65.HIGH_BYTES a) :
    let out := execute 64 M65.HIGH_BITS (fun j => (x.2 j).val) 0 a
    Stream.first M65.SEED (src (false,List.ofFn x.1 ++ List.ofFn (slice 64 M65.HIGH_BYTES out.1)))
      = Wire.rawH src x := by
  have h := highBytes (bits := 4) (by unfold Bits.supported; decide) (by decide) x.2 a zero
  rw [← Mode65.oracleEq,Mode65.oracle,← h]
  rfl

#print axioms commitmentOrder
#print axioms bothModes
#print axioms responseEq
#print axioms packetEq
#print axioms beforeVerification
#print axioms commitment44
#print axioms commitment65
end LatticePost.Reference.CSource.Writer
