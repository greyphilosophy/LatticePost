import Hardness.Genuine
/-! A precise list of shared statements. The address is a public function
    of the matrix, rounded public key, expansion map, message and signature.
    The proof does not quantify over the original verifier's defining equation. -/
namespace LatticePost.Barrier
open PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded Stream Wire
noncomputable section
set_option exponentiation.threshold 66000
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

abbrev Family := Matrix → Ordinary.Public → Expand → Route
def author (X : Family) (a : Matrix) (x : Witness) (f : Expand) : Wide.Action :=
  published (X a (publicKey x a) f) (real (Wide.honest a (Recovery.secrets x) f))

def Correct (X : Family) : Prop :=
  ∀ a x f m d v h s, (author X a x f m d v h).1 = some s →
    s.1 = h (X a (publicKey x a) f m s)

theorem actualCorrect : Correct actual := by
  intro a x f m d v h s ok
  rw [author,unchanged] at ok
  have z := Audit.acceptedPoint a x f m d (h (Wide.point a m d)) s ok
  rw [actual,z.2,z.1]

-- The alternative address depends on the full framed digest and the
-- response/hint body. Its extra public tag read cannot change the body.
abbrev PublicLabel := Matrix → Ordinary.Public → Expand → Wide.Msg → Body → Digits
def detached (label : PublicLabel) : Family :=
  fun a pub f m s => (m.mu,label a pub f m s.2)

theorem detachedCorrect (label : PublicLabel) : Correct (detached label) := by
  intro a x f m d v h s ok
  simp only [author,published,real] at ok
  obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  rfl

-- One close comparison keeps the actual digit computation, fixing ONLY
-- the seed argument in that computation to a public reference value.
def frozen (reference : Seeds) : PublicLabel :=
  fun a pub f m body => (Ordinary.checkPoint a pub f m.mu (reference,body)).2

theorem frozenEq (reference : Seeds) (a : Matrix) (pub : Ordinary.Public)
    (f : Expand) (m : Wide.Msg) (s : Signature) :
    detached (frozen reference) a pub f m s =
    actual a pub f m (reference,s.2) := rfl

-- Another comparison uses a public body label computable in advance for a
-- fixed body. This is deliberately a toy relation, with no security claim.
def bodyDigits (b : Body) : Digits := fun j =>
  let x := if hj : j.val < 1280 then (524288 - b.1 ⟨j.val,hj⟩).toNat else 0
  Fin.ofNat 16 (x + if b.2 j then 8 else 0)
def light : PublicLabel := fun _ _ _ _ body => bodyDigits body
def exampleSystem := detached light

def ReleasedPacket (X : Family) : Prop :=
  ∀ (a : Matrix) (x : Witness) (f : Expand) (D : DigestMap) (p : Payload)
    (d : Wide.Bundle) (v : Seeds) (h : Oracle) (s : Signature),
    (author X a x f (message D p) d v h).1 = some s →
    (packSig s).length = 3309 ∧
    submission (code p.idx) (packSig s) = some (p,s) ∧
    ∀ past, accepts (X a (publicKey x a) f) D past (code p.idx) (packSig s) h ↔ p ∉ past

theorem publishedPacket {X : Family} (ok : Correct X) : ReleasedPacket X := by
  intro a x f D p d v h s hs
  have eq := ok a x f _ d v h s hs
  simp only [author,published,real] at hs
  obtain ⟨r,old,rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨valid,box⟩ := released p a (Recovery.secrets x) f (D p) d _ r old
  refine ⟨sigSize _ valid,(submissionIff _ _ _ _).mpr ⟨rfl,valid,rfl,box⟩,?_⟩
  intro past
  rw [atPacket _ _ _ p (stamp (X a (publicKey x a) f) (message D p) h r) valid box]
  exact ⟨And.left,fun fresh => ⟨fresh,eq⟩⟩

-- A single common property bundle, with the same actual private sampler,
-- key relation, 33 profiles, canonical parser and uniform table by definition.
structure Shared (X : Family) : Prop where
  digest : ∀ a pub f m s, (X a pub f m s).1 = m.mu
  correct : Correct X
  released : ReleasedPacket X
  sameAttempt : ∀ a x f m d v h,
    (author X a x f m d v h).1.map Prod.snd =
      (real (Wide.honest a (Recovery.secrets x) f) m d v h).1.map Prod.snd ∧
    (author X a x f m d v h).2 = h
  fixed : ∀ a pub f D, FixedLaw (accepts (X a pub f) D)
  agrees : ∀ a rho pub e r pad past tag xs,
    count (fun h => attemptWin a rho pub (external e r pad h) past tag xs) =
      count (accepts (X a pub (expansion e)) (fixedDigest e rho pub) past tag xs)
  freshSimulation : ∀ a sk f pub p t h,
    score Wide.bundles.xs seeds.xs (published (X a pub f) (fresh (Wide.honest a sk f))) p t h =
    score Wide.bundles.xs seeds.xs
      (published (X a pub f) (Wide.simulated a (relation a sk) f)) p t h
  adaptive : ∀ (pk : Matrix → Ordinary.Public) (expand : Matrix → Expand),
    Simulation (fun a => X a (pk a) (expand a))
  maskMarginal : ∀ i (test : Mask (Wide.source i) → Nat),
    total Wide.bundles.xs (fun d => test (d i)) * (Wide.offsets i).xs.length =
      Wide.bundles.xs.length * total (Wide.offsets i).xs test
  commitmentPeak : total setups.xs Wide.peak * 2^2301 <
      setups.xs.length * Wide.bundles.xs.length

theorem common (X : Family) (first : ∀ a pub f m s, (X a pub f m s).1 = m.mu)
    (ok : Correct X) : Shared X where
  digest := first
  correct := ok
  released := publishedPacket ok
  sameAttempt a x f m d v h := by
    have z := sameRelease (X a (publicKey x a) f)
      (real (Wide.honest a (Recovery.secrets x) f)) m d v h
    exact ⟨z.1,z.2.1⟩
  fixed _ _ _ _ := fixedLaw _ _
  agrees _ _ _ _ _ _ _ _ _ := sameAsAttempt _ _ _ _ _ _ _ _ _ _
  freshSimulation _ _ _ _ _ _ _ := exactFresh _ _ _ _ _ _ _
  adaptive _ _ := simulation _
  maskMarginal := Wide.marginal
  commitmentPeak := Wide.averagePeak

theorem genuineShared : Shared actual := common _ (by intros; rfl) actualCorrect
theorem detachedShared (label : PublicLabel) : Shared (detached label) :=
  common _ (by intros; rfl) (detachedCorrect label)
theorem exampleShared : Shared exampleSystem := detachedShared light

#print axioms actualCorrect
#print axioms publishedPacket
#print axioms genuineShared
#print axioms detachedShared
#print axioms exampleShared
end
end LatticePost.Barrier
