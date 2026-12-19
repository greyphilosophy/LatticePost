import RecoveryControl
import RecoveryRelease

/-! Entry points for the generated program. Exact verification is conditional
    on provider agreement. The failure and paired-observation theorems use no
    cryptographic correctness assumption. -/
namespace LatticePost.Reference.CSource.Recovery.Control
open Stream (Byte)
open Seeded (Bytes)
open Wire (ProfileId)
set_option maxRecDepth 1536
set_option maxHeartbeats 600000

def call (m : Mode) (e : Provider) (i : ProfileId) (pk xs : Buffer) :=
  execute m e (Wire.code i) (some pk) (some xs) true (capacity m i)

theorem clears (m : Mode) (e : Provider) (t : Byte) (pk xs : Option Buffer)
    (writable : Bool) (len : Nat) (bad : (execute m e t pk xs writable len).status ≠ 1) :
    (execute m e t pk xs writable len).output = if writable then some (zeros len) else none := by
  rw [refinement] at bad ⊢
  exact failure _ _ _ _ _ _ _ bad

theorem publication44 (e : Provider) (a : Sign44.Matrix) (pk xs : Buffer)
    (src : Wire.Source) (n : Nat) (agree : agrees44 e a pk src n)
    (key : pk.length = 1312) (sig : xs.length = 2420) (i : ProfileId) :
    (call .small e i pk xs).status = 1 ↔
    ∃ msg : Bytes (Codec44.capacity i), ready e ∧
      Recall44.convert (Wire.code i,xs) = some (Sign44.framed i msg,xs) ∧
      Sign44.strictOrdinary a pk src n (Sign44.framed i msg,xs) ∧
      call .small e i pk xs = published .small i pk xs msg := by
  rw [call,refinement,validCall .small e i pk xs key sig,candidateOK]
  apply exists_congr
  intro msg
  have iff := authenticated44 e a pk xs src n agree sig i msg
  constructor
  · intro ok
    obtain ⟨r,c,v⟩ := iff.mp ok
    exact ⟨r,c,v,publish _ _ _ _ _ _ ok⟩
  · rintro ⟨r,c,v,_⟩
    exact iff.mpr ⟨r,c,v⟩

theorem publication65 (e : Provider) (a : PointMass.Matrix) (pk xs : Buffer)
    (src : Wire.Source) (n : Nat) (agree : agrees65 e a pk src n)
    (key : pk.length = 1952) (sig : xs.length = 3309) (i : ProfileId) :
    (call .large e i pk xs).status = 1 ↔
    ∃ msg : Bytes (Wire.capacity i), ready e ∧
      (∃ s, Wire.submission (Wire.code i) xs = some (⟨i,msg⟩,s)) ∧
      Reference.Mode65.strictOrdinary a pk (Key.Import65.topBytes pk) src n
        (Wire.framed ⟨i,msg⟩) xs ∧
      call .large e i pk xs = published .large i pk xs msg := by
  rw [call,refinement,validCall .large e i pk xs key sig,candidateOK]
  apply exists_congr
  intro msg
  have iff := authenticated65 e a pk xs src n agree ⟨i,msg⟩
  constructor
  · intro ok
    obtain ⟨r,c,v⟩ := iff.mp ok
    exact ⟨r,c,v,publish _ _ _ _ _ _ ok⟩
  · rintro ⟨r,c,v,_⟩
    exact iff.mpr ⟨r,c,v⟩

/-- The right-hand sides below refer only to the independent ordinary
    judges and packet decoders. No success premise on the wrapper. -/
theorem complete44 (e : Provider) (a : Sign44.Matrix) (pk xs : Buffer)
    (src : Wire.Source) (n : Nat) (agree : agrees44 e a pk src n)
    (key : pk.length = 1312) (sig : xs.length = 2420) (i : ProfileId) :
    (call .small e i pk xs).status = 1 ↔
    ∃ msg : Bytes (Codec44.capacity i), ready e ∧
      Recall44.convert (Wire.code i,xs) = some (Sign44.framed i msg,xs) ∧
      Sign44.strictOrdinary a pk src n (Sign44.framed i msg,xs) := by
  rw [call,refinement,validCall .small e i pk xs key sig,candidateOK]
  exact exists_congr (authenticated44 e a pk xs src n agree sig i)

theorem complete65 (e : Provider) (a : PointMass.Matrix) (pk xs : Buffer)
    (src : Wire.Source) (n : Nat) (agree : agrees65 e a pk src n)
    (key : pk.length = 1952) (sig : xs.length = 3309) (i : ProfileId) :
    (call .large e i pk xs).status = 1 ↔
    ∃ msg : Bytes (Wire.capacity i), ready e ∧
      (∃ s, Wire.submission (Wire.code i) xs = some (⟨i,msg⟩,s)) ∧
      Reference.Mode65.strictOrdinary a pk (Key.Import65.topBytes pk) src n
        (Wire.framed ⟨i,msg⟩) xs := by
  rw [call,refinement,validCall .large e i pk xs key sig,candidateOK]
  exact exists_congr (fun msg => authenticated65 e a pk xs src n agree ⟨i,msg⟩)

/-- Use the two conclusions of Key.Import44.recoverReport directly. -/
theorem issue44 (e : Provider) (a : Sign44.Matrix) (pk xs : Buffer)
    (src : Wire.Source) (n : Nat) (le : 248 ≤ n) (agree : agrees44 e a pk src n)
    (setup : ready e) (i : ProfileId) (msg : Bytes (Codec44.capacity i))
    (g : Guarantee .small i pk xs msg ∧
      ∀ j, 248 ≤ j → Sign44.strictOrdinary a pk src j (Sign44.framed i msg,xs)) :
    call .small e i pk xs = published .small i pk xs msg ∧
    gate .small (List.ofFn msg) xs (call .small e i pk xs) = (1,xs) := by
  have reply := (agree _ _).mpr (g.2 n le)
  rw [call,refinement,← request]
  exact g.1.issue e setup (by rw [frame44]; exact reply)

/-- Use the two conclusions of Key.Import65.recoverReport directly. -/
theorem issue65 (e : Provider) (a : PointMass.Matrix) (pk xs : Buffer)
    (src : Wire.Source) (n : Nat) (le : 248 ≤ n) (agree : agrees65 e a pk src n)
    (setup : ready e) (p : Wire.Payload)
    (g : Guarantee .large p.idx pk xs p.data ∧
      ∀ j, 248 ≤ j → Reference.Mode65.strictOrdinary a pk (Key.Import65.topBytes pk)
        src j (Wire.framed p) xs) :
    call .large e p.idx pk xs = published .large p.idx pk xs p.data ∧
    gate .large (List.ofFn p.data) xs (call .large e p.idx pk xs) = (1,xs) := by
  have reply := (agree _ _).mpr (g.2 n le)
  rw [call,refinement,← request]
  exact g.1.issue e setup (by rw [frame65]; exact reply)

/-- A provider that fails setup or declines this frame cannot cause the
    caller to issue a signature, even for an honest model candidate. -/
theorem blocked (m : Mode) (e : Provider) (i : ProfileId) (pk xs : Buffer)
    (msg : Bytes (capacity m i)) (g : Guarantee m i pk xs msg)
    (no : ¬ (ready e ∧ e.verify m pk xs (frame m (Wire.code i) (List.ofFn msg)) = 1)) :
    let r := call m e i pk xs
    r.status ≠ 1 ∧ r.output = some (zeros (capacity m i)) ∧
      gate m (List.ofFn msg) xs r = (-2,zeros (layout m).signatureBytes) := by
  have fail : (call m e i pk xs).status ≠ 1 := by
    rw [call,refinement,← request,g.report e,Ne,verified]
    exact no
  exact ⟨fail,clears _ _ _ _ _ _ _ fail,gateFailure _ _ _ _ (.inl fail)⟩

/-- Keep the length of the unpublished signature. All other event fields,
    including the public key and the complete framed message, are retained. -/
def observeCall : Call → Call
  | .verify xs input => .verify (zeros xs.length) input
  | c => c

def observation (r : Report) :=
  (r.status,r.output,r.decisions,r.calls.map observeCall)

theorem paired (m : Mode) (i : ProfileId) (pk left right : Buffer)
    (msg : Bytes (capacity m i)) (a : Guarantee m i pk left msg)
    (b : Guarantee m i pk right msg) (x y : Provider)
    (key : x.key = y.key) (ctx : x.context = y.context)
    (init : x.init = 1 ↔ y.init = 1)
    (reply : ready x →
      let f := frame m (Wire.code i) (List.ofFn msg)
      (x.verify m pk left f = 1 ↔ y.verify m pk right f = 1) ∧
      (x.verify m pk left f = 0 ↔ y.verify m pk right f = 0)) :
    observation (call m x i pk left) = observation (call m y i pk right) := by
  rw [call,call,refinement,refinement,← request,← request,a.report x,b.report y]
  by_cases both : x.key = true ∧ x.context = true
  · obtain ⟨k,c⟩ := both
    by_cases h : x.init = 1
    · obtain ⟨ok,bad⟩ := reply ⟨k,c,h⟩
      simp only [verify,← key,← ctx,k,c,Bool.and_self,if_true,← init,h,ok,bad]
      split <;> simp [observation,observeCall,a.signatureSize,b.signatureSize,cleanup]
    · simp [verify,← key,← ctx,k,c,← init,h,observation,observeCall,cleanup]
  · simp [verify,← key,← ctx,both,observation,observeCall,cleanup]

#print axioms clears
#print axioms publication44
#print axioms publication65
#print axioms issue44
#print axioms issue65
#print axioms complete44
#print axioms complete65
#print axioms blocked
#print axioms paired
end LatticePost.Reference.CSource.Recovery.Control
