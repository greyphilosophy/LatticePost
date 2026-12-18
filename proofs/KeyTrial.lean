import KeySetup
import PolyRecovery

/-! Run a trial directly with the three stored arrays and cached digest.
    The trial never needs to reconstruct the short vectors. -/
namespace LatticePost.Reference.CSource.Expansion
open Seeded (Bytes)
open Recovery (Buffer Guarantee)
open Polynomial
open Transform (Poly)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def calculate {l k : Nat} (s : Stored l k) (y : Fin (l*256) → Int)
    (w : Fin k → Words) (c : Poly) : Coefficients l k :=
  let challenge := Polynomial.forward (Polynomial.words c)
  ⟨fun i => Polynomial.response (y i) (flat (fun col => product (s.first col) challenge) i),
   flat (fun row j => Polynomial.residual (w row j) (product (s.second row) challenge j)),
   flat (fun row j => Polynomial.adjustment (product (s.tail row) challenge j))⟩

theorem calculateEq {l k : Nat} (s₁ : Fin l → ClassicalGame.Signed)
    (s₂ t₀ : Fin k → ClassicalGame.Signed) (y : Fin (l*256) → Int)
    (w : Fin k → Words) (c : Poly) :
    calculate (expected s₁ s₂ t₀) y w c = assemble y w s₁ s₂ t₀ c := by
  simp only [calculate,expected,assemble,multiply]

section Mode44
variable (src : Wire.Source) (raw pk : Buffer) (s : State44) (i : Wire.ProfileId) (msg : Bytes (Codec44.capacity i)) (b : Bytes 4276)

def run44 : Option (Bool × Buffer) :=
  (offsets44 i b).bind fun x =>
    let lo := (Candidate.prepare .small i msg).2
    let y := draw44 lo x
    let mu := Stream.first 64 (src (false,List.ofFn s.tr ++ [0,0] ++ Sign44.framed i msg))
    let v := seed44 src mu s.a y
    (BallArray.sample 39 217 (src (false,List.ofFn v))).map fun c =>
      let q := calculate s.vectors y (row44 s.a y) c
      output (List.ofFn v) (HintLoop.finish .small (Codec44.width i) lo q.z q.r q.v)

theorem run44Eq (ok : setup44 src raw pk = some s) :
    let sk := secret44 (Key.read Key.mode44 raw pk)
    run44 src s i msg b = fromBytes44 s.a sk src pk i msg (Sign44.relation s.a sk) b := by
  have h := (setup44Iff src raw pk s).mp ok
  simp only [run44,h.2.2.1,h.2.2.2,model44,calculateEq]
  rfl

theorem trial44Eq (ok : setup44 src raw pk = some s) :
    run44 src s i msg b =
      (Sign44.Machine.trial s.a (secret44 (Key.read Key.mode44 raw pk)) src pk i msg
        (InputWords.read b)).map (Polynomial.encode Sign44.packSig 2388) := by
  rw [run44Eq src raw pk s i msg b ok,bytes44Eq]

theorem recover44 (ok : setup44 src raw pk = some s) (sig : Buffer)
    (hit : run44 src s i msg b = some (true,sig)) :
    Guarantee .small i pk sig msg := by
  have key := (setup44Iff src raw pk s).mp ok
  have len := ((Key.sizes44 raw pk).mp key.2.1.1).2
  rw [run44Eq src raw pk s i msg b ok] at hit
  exact candidate44 s.a _ src pk len i msg _ b sig hit

#print axioms trial44Eq
#print axioms recover44
end Mode44

section Mode65
variable (src : Wire.Source) (raw pk : Buffer) (s : State65) (p : Wire.Payload) (b : Bytes 5300)

def run65 : Option (Bool × Buffer) :=
  (offsets65 p.idx b).bind fun x =>
    let lo := (Candidate.prepare .large p.idx p.data).2
    let y := draw65 lo x
    let mu := Stream.first 64 (src (false,Wire.messageBytes s.tr p))
    let v := seed65 src mu s.a y
    (BallArray.sample 49 207 (Wire.rawBall src v)).map fun c =>
      let q := calculate s.vectors y (row65 s.a y) c
      output (List.ofFn v) (HintLoop.finish .large (Wide.width p.idx) lo q.z q.r q.v)

theorem run65Eq (ok : setup65 src raw pk = some s) :
    let sk := secret65 (Key.read Key.mode65 raw pk)
    run65 src s p b = fromBytes65 s.a sk src pk p (ClassicalGame.relation s.a sk) b := by
  have h := (setup65Iff src raw pk s).mp ok
  simp only [run65,h.2.2.1,h.2.2.2,model65,calculateEq]
  rfl

theorem trial65Eq (ok : setup65 src raw pk = some s) :
    run65 src s p b =
      (Reference.Mode65.trial s.a (secret65 (Key.read Key.mode65 raw pk)) src pk p
        (InputWords.read b)).map (Polynomial.encode Wire.packSig 3261) := by
  rw [run65Eq src raw pk s p b ok,bytes65Eq]

theorem recover65 (ok : setup65 src raw pk = some s) (sig : Buffer)
    (hit : run65 src s p b = some (true,sig)) :
    Guarantee .large p.idx pk sig p.data := by
  have key := (setup65Iff src raw pk s).mp ok
  have len := ((Key.sizes65 raw pk).mp key.2.1.1).2
  rw [run65Eq src raw pk s p b ok] at hit
  exact candidate65 s.a _ src pk len p _ b sig hit

#print axioms trial65Eq
#print axioms recover65
end Mode65

end LatticePost.Reference.CSource.Expansion
