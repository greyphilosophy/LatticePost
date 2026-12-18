import KeyTrial

/-! Successful stored-array trials verify using the supplied public bytes. -/
namespace LatticePost.Reference.CSource.Expansion
open Seeded (Bytes)
open Recovery (Buffer)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

private theorem unpack {α : Type} {pack : α → Buffer} {size : Nat}
    {answer : Option (Option α)} {sig : Buffer}
    (hit : answer.map (Polynomial.encode pack size) = some (true,sig)) :
    ∃ s, answer = some (some s) ∧ sig = pack s := by
  obtain ⟨v,h,eq⟩ := Option.map_eq_some_iff.mp hit
  cases v with
  | none => cases eq
  | some s => exact ⟨s,h,(Prod.mk.inj eq).2.symm⟩

theorem ordinary44 (src : Wire.Source) (raw pk : Buffer) (s : State44)
    (i : Wire.ProfileId) (msg : Bytes (Codec44.capacity i)) (b : Bytes 4276)
    (f : Sign44.Expand) (agrees : ∀ v c, Sign44.ball src v = some c → f v = c)
    (ok : setup44 src raw pk = some s) (sig : Buffer)
    (hit : run44 src s i msg b = some (true,sig)) :
    sig.length = 2420 ∧
    Recall44.convert (Wire.code i,sig) = some (Sign44.framed i msg,sig) ∧
    Sign44.ordinary s.a pk src f (Sign44.framed i msg,sig) := by
  rw [trial44Eq src raw pk s i msg b ok] at hit
  obtain ⟨u,h,rfl⟩ := unpack hit
  have key := (setup44Iff src raw pk s).mp ok
  have pub := Key.Import44.installedPK s.a src raw pk key.2.1
  change Sign44.Machine.trial s.a (Key.Import44.secret raw pk) src pk i msg
    (InputWords.read b) = some (some u) at h
  have h' := (congrArg (fun k => Sign44.Machine.trial s.a (Key.Import44.secret raw pk)
    src k i msg (InputWords.read b)) pub.symm).trans h
  have result := Sign44.Machine.honest s.a (Key.Import44.secret raw pk)
    (Wire.front 32 pk) src f agrees i msg _ u h'
  rw [← pub] at result
  exact result

theorem ordinary65 (src : Wire.Source) (raw pk : Buffer) (s : State65)
    (p : Wire.Payload) (b : Bytes 5300)
    (ok : setup65 src raw pk = some s) (sig : Buffer)
    (hit : run65 src s p b = some (true,sig)) :
    sig.length = 3309 ∧
    (∃ u, Reference.Mode65.recover (Wire.code p.idx) sig = some (p,u)) ∧
    ∃ test : QuantumForgery.Check,
      RoundedBridge.byteJudge src (Wire.front 32 pk) s.a (Key.Import65.topBytes pk)
        (some (Wire.framed p,sig)) = some test ∧
      test.accept (Wire.rawH src test.input) = true := by
  rw [trial65Eq src raw pk s p b ok] at hit
  obtain ⟨u,h,rfl⟩ := unpack hit
  have key := (setup65Iff src raw pk s).mp ok
  have pub := Key.Import65.installedPK s.a src raw pk key.2.1
  let x := Key.witness Key.mode65 raw pk
  change Reference.Mode65.trial s.a (LatticePost.Recovery.secrets x) src pk p
    (InputWords.read b) = some (some u) at h
  have h' := (congrArg (fun k => Reference.Mode65.trial s.a (LatticePost.Recovery.secrets x)
    src k p (InputWords.read b)) pub.1.symm).trans h
  have result := Reference.Mode65.honest s.a x (Wire.front 32 pk) src p _ u h'
  unfold Reference.Mode65.correct at result
  rw [Reference.Mode65.serializeEq] at result
  rw [pub.2]
  exact ⟨result.1,⟨u,result.2.1⟩,result.2.2⟩

#print axioms ordinary44
#print axioms ordinary65
end LatticePost.Reference.CSource.Expansion
