import CallerGate
import KeyJudge

/-! Calls for supported profiles, exact buffer dimensions and installed keys.
    The caller is allowed to run out of either budget or encounter provider
    failures. A released packet has a charged origin and a strict verifier. -/
namespace LatticePost.Reference.CSource.Caller
open Recovery (Mode Buffer capacity layout zeros)
open Seeded (Bytes)
open Wire (ProfileId)
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {n : Nat} {m : Mode} {i : ProfileId}
variable {msg : Bytes (capacity m i)} {pk : Buffer} {f : Trial n} {judge : Buffer → Prop}

def input (m : Mode) (i : ProfileId) (msg : Bytes (capacity m i)) (alloc hash : Bool) : Input :=
  let encoded := (List.ofFn (Candidate.prepare m i msg).1).all fun w => w.val == 0
  ⟨true,true,true,(layout m).signatureBytes,capacity m i,Wire.code i,alloc,encoded,hash⟩

theorem inputEq (m : Mode) (i : ProfileId) (msg : Bytes (capacity m i)) (alloc hash : Bool) :
    valid m (input m i msg alloc hash) = true ∧
    prepared (input m i msg alloc hash) = (alloc && hash) := by
  have pos := (Recovery.widths m i).2.2.2
  have zero : ∀ j, ((Candidate.prepare m i msg).1 j).val = 0 := by
    cases m
    · exact (Candidate.prepare44 i msg).1
    · exact (Candidate.prepare65 ⟨i,msg⟩).1
  have all : ((List.ofFn (Candidate.prepare m i msg).1).all fun w => w.val == 0) = true := by
    rw [List.all_eq_true]
    intro a h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    simp [zero]
  simp [valid,prepared,input,Recovery.recognizedSize,Nat.ne_of_gt pos,all]

def tape (m : Mode) (i : ProfileId) (msg : Bytes (capacity m i)) (pk : Buffer)
    (f : Trial n) (xs : Nat → Draw n) (j : Nat) := (step m i msg pk f (xs j)).event

def sign (m : Mode) (i : ProfileId) (msg : Bytes (capacity m i)) (pk : Buffer)
    (f : Trial n) (xs : Nat → Draw n) (alloc hash : Bool) (start left cap : Nat) :=
  execute m (input m i msg alloc hash) (tape m i msg pk f xs) start left cap

theorem signEq (xs : Nat → Draw n) (alloc hash : Bool) (start left cap : Nat) :
    sign m i msg pk f xs alloc hash start left cap =
    observe true (layout m).signatureBytes left
      (Signer.call true (alloc && hash) (tape m i msg pk f xs) start left cap) := by
  rw [sign,refinement,(inputEq ..).1,(inputEq ..).2]
  rfl

def declined (f : Trial n) (x : Draw n) :=
  complete x ∧ ∃ suffix, f x.bytes = some (false,suffix)

def Origin (m : Mode) (i : ProfileId) (msg : Bytes (capacity m i)) (pk : Buffer)
    (f : Trial n) (xs : Nat → Draw n) (start left cap : Nat) (r : Receipt) (sig : Buffer) :=
  ∃ k, k < min cap left ∧ r.used = k+1 ∧ r.left + r.used = left ∧
    (∀ j, j < k → declined f (xs (start+j))) ∧
    complete (xs (start+k)) ∧ f (xs (start+k)).bytes = some (true,sig) ∧
    permits m i msg pk sig (xs (start+k)).provider ∧
    (step m i msg pk f (xs (start+k))).report = some (Recovery.published m i pk sig msg)

theorem release (h : Correct m i msg pk f judge) (xs : Nat → Draw n)
    (alloc hash : Bool) (start left cap : Nat) :
    let r := sign m i msg pk f xs alloc hash start left cap
    r.status = 1 → alloc = true ∧ hash = true ∧
      ∃ sig, r.output = some sig ∧ Origin m i msg pk f xs start left cap r sig ∧
        Recovery.Guarantee m i pk sig msg ∧ judge sig := by
  rw [signEq]
  let t := tape m i msg pk f xs
  let z := Signer.call true (alloc && hash) t start left cap
  intro r ok
  change code z.status = 1 at ok
  obtain ⟨sig,eq⟩ : ∃ sig, z.status = .sent sig := by
    cases zs : z.status <;> simp [zs,code] at ok ⊢
  have prep : (alloc && hash) = true := by
    apply Classical.byContradiction
    intro no
    simp [z,Signer.call,no] at eq
    split at eq <;> contradiction
  obtain ⟨k,hk,used,prior,last⟩ := Signer.release t eq
  obtain ⟨good,hit,allowed⟩ := (sent h _ sig).mp last
  have full := (attemptEq ..).mpr ⟨good,hit⟩
  have report := issued h (xs (start+k)) sig full allowed
  have budget := (Signer.budget true (alloc && hash) t start left cap).2.2
    (by change z.status ≠ .error; rw [eq]; simp)
  refine ⟨(Bool.and_eq_true _ _).mp prep |>.1,(Bool.and_eq_true _ _).mp prep |>.2,
    sig,?_,⟨k,hk,used,budget,?_,good,hit,allowed,by rw [report]⟩,h _ _ hit⟩
  · change some (Signer.output _ z) = some sig
    simp [Signer.output,eq]
  · exact fun j hj => retry _ |>.mp (prior j hj)

theorem correct44 (src : Wire.Source) (raw pk : Buffer) (s : Expansion.State44)
    (i : ProfileId) (msg : Bytes (Codec44.capacity i))
    (ok : Expansion.setup44 src raw pk = some s) :
    Correct .small i msg pk (Expansion.run44 src s i msg)
      (fun sig => ∀ j, 248 ≤ j → Sign44.strictOrdinary s.a pk src j (Sign44.framed i msg,sig)) :=
  fun b => Expansion.strict44 src raw pk s i msg b ok

theorem correct65 (src : Wire.Source) (raw pk : Buffer) (s : Expansion.State65)
    (p : Wire.Payload) (ok : Expansion.setup65 src raw pk = some s) :
    Correct .large p.idx p.data pk (Expansion.run65 src s p)
      (fun sig => ∀ j, 248 ≤ j → Reference.Mode65.strictOrdinary s.a pk (Key.Import65.topBytes pk)
        src j (Wire.framed p) sig) :=
  fun b => Expansion.strict65 src raw pk s p b ok

#print axioms signEq
#print axioms release
#print axioms correct44
#print axioms correct65
end LatticePost.Reference.CSource.Caller
