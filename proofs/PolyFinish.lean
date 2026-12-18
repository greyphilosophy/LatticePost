import PolyCoefficients

/-! The polynomial path feeds the actual suffix model. Recovery holds
    for an arbitrary challenge and expanded data. Agreement with each
    signing check also uses a coherent relation and distinct positions. -/
namespace LatticePost.Reference.CSource.Polynomial
open Transform (Poly)
open Recovery (Buffer layout Guarantee)
open Seeded (Bytes)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

section Mode44
variable (a : Sign44.Matrix) (sk : Sign44.Secrets) (t : Sign44.Full)
    (i : Wire.ProfileId) (msg : Bytes (Codec44.capacity i)) (x : Sign44.Mask (Sign44.source i)) (c : Poly)

def trial44 : Coefficients 4 4 :=
  coefficients44 a sk t (draw44 (Sign44.lower i msg) x) c

theorem inputs44 :
    let q := trial44 a sk t i msg x c
    HintLoop.Inputs .small (Codec44.width i) (Sign44.lower i msg) q.z q.r q.v := by
  have h := bound44 i msg x
  have ok : Bounds (trial44 a sk t i msg x c) := by
    rw [trial44,coefficients44Eq _ _ _ _ _ h]
    exact ranges _ _ _ _ _ _ h
  refine ⟨?_,?_,ok.raw,ok.residual⟩
  · have s := (widths i).1
    simp only [Candidate.limit]
    omega
  · intro j
    have h := Reference.lowerBound i msg j
    omega

def finish44 :=
  let q := trial44 a sk t i msg x c
  HintLoop.finish .small (Codec44.width i) (Sign44.lower i msg) q.z q.r q.v

theorem recovery44 (pk : Buffer) (len : pk.length = (layout .small).publicBytes)
    (seed : Sign44.Seeds) (ok : (finish44 a sk t i msg x c).1 = true) :
    Guarantee .small i pk (List.ofFn seed ++ (finish44 a sk t i msg x c).2) msg := by
  let q := trial44 a sk t i msg x c
  have h := HintLoop.beforeVerification .small i msg pk len seed q.z q.r q.v
    (inputs44 a sk t i msg x c).raw
  rw [(Candidate.prepare44 i msg).2] at h
  exact h ok

variable (f : Sign44.Expand) (seed : Sign44.Seeds)

theorem check44 (nd : ((f seed).val.map Prod.fst).Nodup) :
    let q := trial44 a sk (Sign44.relation a sk) i msg x (Ball.coeff (f seed).val)
    Reference.finish44 (Codec44.width i) (Sign44.lower i msg) q.z q.r q.v seed =
      Sign44.check (w := Codec44.width i) a sk f (Sign44.lower i msg) x seed := by
  dsimp only
  rw [trial44,coefficients44Eq _ _ _ _ _ (bound44 i msg x)]
  exact Sign44.Machine.finishEq a sk f i msg x seed nd

theorem mode44 (nd : ((f seed).val.map Prod.fst).Nodup) :
    let out := finish44 a sk (Sign44.relation a sk) i msg x (Ball.coeff (f seed).val)
    match Sign44.check (w := Codec44.width i) a sk f (Sign44.lower i msg) x seed with
    | none => out = (false,List.replicate 2388 0)
    | some s => out.1 = true ∧ List.ofFn seed ++ out.2 = Sign44.packSig s := by
  have h := HintLoop.mode44 (inputs44 a sk (Sign44.relation a sk) i msg x
    (Ball.coeff (f seed).val)) seed
  dsimp only at h
  rw [check44 a sk i msg x f seed nd] at h
  exact h

#print axioms mode44
#print axioms recovery44
end Mode44

section Mode65
variable (a : PointMass.Matrix) (sk : ClassicalGame.Secrets) (t : ClassicalGame.Full)
    (p : Wire.Payload) (x : PointMass.Mask (Wide.source p.idx)) (c : Poly)

def trial65 : Coefficients 5 6 :=
  coefficients65 a sk t (draw65 (Reference.Mode65.lower p) x) c

theorem inputs65 :
    let q := trial65 a sk t p x c
    HintLoop.Inputs .large (Wide.width p.idx) (Reference.Mode65.lower p) q.z q.r q.v := by
  have h := bound65 p x
  have ok : Bounds (trial65 a sk t p x c) := by
    rw [trial65,coefficients65Eq _ _ _ _ _ h]
    exact ranges _ _ _ _ _ _ h
  refine ⟨?_,?_,ok.raw,ok.residual⟩
  · have s := (widths p.idx).2
    simp only [Candidate.limit]
    omega
  · intro j
    have h := Reference.Mode65.lowerBound p j
    omega

def finish65 :=
  let q := trial65 a sk t p x c
  HintLoop.finish .large (Wide.width p.idx) (Reference.Mode65.lower p) q.z q.r q.v

theorem recovery65 (pk : Buffer) (len : pk.length = (layout .large).publicBytes)
    (seed : Seeds) (ok : (finish65 a sk t p x c).1 = true) :
    Guarantee .large p.idx pk (List.ofFn seed ++ (finish65 a sk t p x c).2) p.data := by
  let q := trial65 a sk t p x c
  have h := HintLoop.beforeVerification .large p.idx p.data pk len seed q.z q.r q.v
    (inputs65 a sk t p x c).raw
  rw [(Candidate.prepare65 p).2] at h
  exact h ok

variable (f : ClassicalGame.Expand) (seed : Seeds)

theorem check65 (nd : ((f seed).val.map Prod.fst).Nodup) :
    let q := trial65 a sk (ClassicalGame.relation a sk) p x (Ball.coeff (f seed).val)
    Reference.Mode65.finish (Wide.width p.idx) (Reference.Mode65.lower p) q.z q.r q.v seed =
      ClassicalGame.check (w := Wide.width p.idx) a sk f (Reference.Mode65.lower p) x seed := by
  dsimp only
  rw [trial65,coefficients65Eq _ _ _ _ _ (bound65 p x)]
  exact Reference.Mode65.finalizeEq a sk f p x seed nd

theorem mode65 (nd : ((f seed).val.map Prod.fst).Nodup) :
    let out := finish65 a sk (ClassicalGame.relation a sk) p x (Ball.coeff (f seed).val)
    match ClassicalGame.check (w := Wide.width p.idx) a sk f (Reference.Mode65.lower p) x seed with
    | none => out = (false,List.replicate 3261 0)
    | some s => out.1 = true ∧ List.ofFn seed ++ out.2 = Wire.packSig s := by
  have h := HintLoop.mode65 (inputs65 a sk (ClassicalGame.relation a sk) p x
    (Ball.coeff (f seed).val)) seed
  dsimp only at h
  rw [check65 a sk p x f seed nd] at h
  exact h

#print axioms mode65
#print axioms recovery65
end Mode65

end LatticePost.Reference.CSource.Polynomial
