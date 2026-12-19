import CallerRelease

/-! The forward direction. A complete candidate following only ordinary
    rejections is released when the ready provider agrees with the strict
    byte verifier. No later input is constrained. -/
namespace LatticePost.Reference.CSource.Caller
open Recovery (Mode Buffer capacity)
open Seeded (Bytes)
open Wire (ProfileId)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {n : Nat} {m : Mode} {i : ProfileId}
variable {msg : Bytes (capacity m i)} {pk : Buffer} {f : Trial n} {judge : Buffer → Prop}

theorem sendAt (t : Nat → Signer.Event Buffer) (start space k : Nat) (sig : Buffer)
    (fits : k < space) (prior : Signer.retries t start k)
    (hit : t (start+k) = some (some sig)) :
    Signer.run t start space = ⟨k+1,.sent sig⟩ := by
  induction k generalizing start space with
  | zero =>
    cases space with
    | zero => omega
    | succ n => simp [Signer.run,show t start = some (some sig) from hit]
  | succ k ih =>
    cases space with
    | zero => omega
    | succ n =>
      obtain ⟨retry,rest⟩ := (Signer.nextRetries t start k).mp prior
      rw [show start+(k+1) = start+1+k by omega] at hit
      rw [Signer.run,retry]
      exact congrArg Signer.bump (ih (start+1) n (by omega) rest hit)

theorem firstRelease (h : Correct m i msg pk f judge) (xs : Nat → Draw n)
    (start left cap k : Nat) (sig : Buffer) (fits : k < min cap left)
    (prior : ∀ j, j < k → declined f (xs (start+j))) (good : complete (xs (start+k)))
    (hit : f (xs (start+k)).bytes = some (true,sig))
    (yes : permits m i msg pk sig (xs (start+k)).provider) :
    sign m i msg pk f xs true true start left cap = ⟨k+1,left-(k+1),1,some sig⟩ := by
  have before : Signer.retries (tape m i msg pk f xs) start k :=
    fun j hj => (retry _).mpr (prior j hj)
  have last := (sent h (xs (start+k)) sig).mpr ⟨good,hit,yes⟩
  have eq := sendAt _ _ _ k sig fits before last
  rw [signEq,Bool.true_and,Signer.readyEq,eq]
  rfl

theorem issue44 (src : Wire.Source) (raw pk : Buffer) (s : Expansion.State44)
    (i : Wire.ProfileId) (msg : Bytes (Codec44.capacity i)) (ok : Expansion.setup44 src raw pk = some s)
    (xs : Nat → Draw 4276) (start left cap k : Nat) (sig : Buffer)
    (fits : k < min cap left)
    (prior : ∀ j, j < k → declined (Expansion.run44 src s i msg) (xs (start+j)))
    (good : complete (xs (start+k)))
    (hit : Expansion.run44 src s i msg (xs (start+k)).bytes = some (true,sig))
    (ready : Recovery.ready (xs (start+k)).provider) (count : Nat) (le : 248 ≤ count)
    (agree : Recovery.agrees44 (xs (start+k)).provider s.a pk src count) :
    sign .small i msg pk (Expansion.run44 src s i msg) xs true true start left cap =
      ⟨k+1,left-(k+1),1,some sig⟩ := by
  have correct := correct44 src raw pk s i msg ok
  apply firstRelease correct xs start left cap k sig fits prior good hit
  refine ⟨ready,?_⟩
  rw [Recovery.frame44]
  exact (agree _ _).mpr ((correct _ _ hit).2 count le)

theorem issue65 (src : Wire.Source) (raw pk : Buffer) (s : Expansion.State65)
    (p : Wire.Payload) (ok : Expansion.setup65 src raw pk = some s)
    (xs : Nat → Draw 5300) (start left cap k : Nat) (sig : Buffer)
    (fits : k < min cap left)
    (prior : ∀ j, j < k → declined (Expansion.run65 src s p) (xs (start+j)))
    (good : complete (xs (start+k)))
    (hit : Expansion.run65 src s p (xs (start+k)).bytes = some (true,sig))
    (ready : Recovery.ready (xs (start+k)).provider) (count : Nat) (le : 248 ≤ count)
    (agree : Recovery.agrees65 (xs (start+k)).provider s.a pk src count) :
    sign .large p.idx p.data pk (Expansion.run65 src s p) xs true true start left cap =
      ⟨k+1,left-(k+1),1,some sig⟩ := by
  have correct := correct65 src raw pk s p ok
  apply firstRelease correct xs start left cap k sig fits prior good hit
  refine ⟨ready,?_⟩
  rw [Recovery.frame65 p]
  exact (agree _ _).mpr ((correct _ _ hit).2 count le)

#print axioms firstRelease
#print axioms issue44
#print axioms issue65
end LatticePost.Reference.CSource.Caller
