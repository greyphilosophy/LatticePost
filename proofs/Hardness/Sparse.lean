import Hardness.Separation
/-! A stronger comparison changes just one response/hint body, common to
    every key. All other packets are judged identically, point by point.
    Every real signing attempt differs with tiny probability, even when
    the entire challenge table is fixed arbitrarily in advance. -/
namespace LatticePost.Barrier
open PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded Stream Wire
noncomputable section
set_option exponentiation.threshold 66000
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

def patched (b : Body) : Family := fun a pub f m s =>
  if s.2 = b then exampleSystem a pub f m s else actual a pub f m s

def Off (b : Body) (X : Family) : Prop :=
  ∀ a pub f m s, s.2 ≠ b → X a pub f m s = actual a pub f m s

theorem patchedOff (b : Body) : Off b (patched b) := by
  intro a pub f m s ne
  exact if_neg ne

theorem patchedCorrect (b : Body) : Correct (patched b) := by
  intro a x f m d v h s ok
  simp only [author,published,real] at ok
  obtain ⟨old,oldEq,rfl⟩ := Option.map_eq_some_iff.mp ok
  by_cases he : old.2 = b
  · simp only [stamp,patched,he,if_true,exampleSystem,detached]
  · have orig := actualCorrect a x f m d v h
    rw [author,unchanged] at orig
    have e := orig old oldEq
    simp only [stamp,patched,he,if_false,← e]

theorem patchedShared (b : Body) : Shared (patched b) := by
  refine common _ ?_ (patchedCorrect b)
  intros; unfold patched; split <;> rfl

def Avoids (b : Body) (tag : Byte) (xs : List Byte) : Prop :=
  ∀ p s, submission tag xs = some (p,s) → s.2 ≠ b

theorem offPacket {X : Family} {b : Body} (agree : Off b X)
    (a : Matrix) (rho : Seed) (pub : Ordinary.Public)
    (e : Aux) (r : Roots) (pad : Pads) (past : List Payload)
    (tag : Byte) (xs : List Byte) (no : Avoids b tag xs) (h : Oracle) :
    accepts (X a pub (expansion e)) (fixedDigest e rho pub) past tag xs h ↔
      attemptWin a rho pub (external e r pad h) past tag xs := by
  rw [genuine]
  unfold accepts
  cases he : submission tag xs with
  | none => rfl
  | some pair =>
    obtain ⟨p,s⟩ := pair
    simp only [agree _ _ _ _ _ (no p s he)]

-- A fixed response and fixed seed determine at most one offset vector.
def possible (sk : Secrets) (f : Expand) (m : Wide.Msg) (b : Body)
    (o : Mask (Wide.source m.idx)) (v : Seeds) :=
  indicator (respond (maskAt (w := Wide.width m.idx) m.lo o) sk (f v) = b.1)

theorem oneOffset (sk : Secrets) (f : Expand) (m : Wide.Msg) (b : Body) (v : Seeds) :
    total (Wide.offsets m.idx).xs (fun o => possible sk f m b o v) ≤ 1 := by
  apply atMostOne _ (Wide.offsets m.idx).once
  · intro o; unfold possible indicator; split <;> omega
  · intro o w ho hw
    unfold possible indicator at ho hw
    split at ho <;> try contradiction
    split at hw <;> try contradiction
    rename_i a c
    have both := a.trans c.symm
    funext i
    have hi := congrFun both i
    unfold respond maskAt at hi
    apply Fin.ext
    omega

def choices (sk : Secrets) (f : Expand) (m : Wide.Msg) (b : Body)
    (o : Mask (Wide.source m.idx)) := total seeds.xs (possible sk f m b o)

theorem fewOffsets (sk : Secrets) (f : Expand) (m : Wide.Msg) (b : Body) :
    total (Wide.offsets m.idx).xs (choices sk f m b) ≤ 2^384 := by
  unfold choices
  rw [PointMass.commute]
  have h := boundSum seeds.xs _ 1 (oneOffset sk f m b)
  rwa [Nat.mul_one,show seeds.xs.length = 2^384 from seeds.size] at h

theorem rareChoices (sk : Secrets) (f : Expand) (m : Wide.Msg) (b : Body) :
    total Wide.bundles.xs (fun d => choices sk f m b (d m.idx)) * 2^14018 ≤
      Wide.bundles.xs.length := by
  have w : 2439 ≤ Wide.source m.idx := (Wide.sizes _).2.2.1
  have cap : 2^384 * 2^14018 ≤ (Wide.offsets m.idx).xs.length := by
    rw [Space.size]
    exact Nat.le_trans (by decide +kernel : 2^384 * 2^14018 ≤ 2439^1280)
      (Nat.pow_le_pow_left w _)
  have pos : 0 < (Wide.offsets m.idx).xs.length := by
    rw [Space.size]; exact Nat.pow_pos (Wide.positive _)
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_right_comm,Wide.marginal,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ (fewOffsets sk f m b)) cap)

def changed (X : Family) (a : Matrix) (x : Witness) (f : Expand)
    (m : Wide.Msg) (v : Seeds) (h : Oracle) (d : Wide.Bundle) :=
  indicator (author X a x f m d v h ≠ real (Wide.honest a (Recovery.secrets x) f) m d v h)

theorem changedLe {X : Family} {b : Body} (agree : Off b X)
    (a : Matrix) (x : Witness) (f : Expand) (m : Wide.Msg) (v : Seeds) (h : Oracle)
    (d : Wide.Bundle) :
    changed X a x f m v h d ≤ choices (Recovery.secrets x) f m b (d m.idx) := by
  let sk := Recovery.secrets x
  let seed := h (Wide.point a m d)
  let out := (Wide.honest a sk f).check m d seed
  have hb (s : Signature) (hs : out = some s) (eq : s.2 = b) :
      possible sk f m b (d m.idx) seed = 1 := by
    unfold out at hs
    simp only [Wide.honest,ClassicalGame.check,after] at hs
    split at hs <;> try contradiction
    split at hs <;> try contradiction
    cases hs
    exact if_pos (congrArg Prod.fst eq)
  unfold changed
  change indicator ((out.map (stamp (X a (publicKey x a) f) m h), h) ≠ (out,h)) ≤ _
  cases ok : out with
  | none => simp [indicator]
  | some s =>
    by_cases eq : s.2 = b
    · have z := termLe seeds.xs (possible sk f m b (d m.idx)) (seeds.all seed)
      rw [hb s ok eq] at z
      exact Nat.le_trans (by unfold indicator; split <;> omega) z
    · have orig := actualCorrect a x f m d v h
      rw [author,unchanged] at orig
      have e := orig s ok
      simp only [Option.map_some,stamp,agree _ _ _ _ _ eq,← e,indicator,ne_eq,not_true,if_false]
      exact Nat.zero_le _

def Close (X : Family) : Prop :=
  ∀ a x f m v h, total Wide.bundles.xs (changed X a x f m v h) * 2^14018 ≤
    Wide.bundles.xs.length

theorem rareChange {X : Family} {b : Body} (agree : Off b X) : Close X := by
  intro a x f m v h
  exact Nat.le_trans (Nat.mul_le_mul_right _ (monotone _ (changedLe agree a x f m v h)))
    (rareChoices _ _ _ _)

structure Near (b : Body) (X : Family) : Prop extends Shared X where
  off : Off b X
  close : Close X

theorem actualNear (b : Body) : Near b actual :=
  ⟨genuineShared,(fun _ _ _ _ _ _ => rfl),rareChange (b := b) (fun _ _ _ _ _ _ => rfl)⟩

theorem patchedNear (b : Body) : Near b (patched b) :=
  ⟨patchedShared b,patchedOff b,rareChange (patchedOff b)⟩

theorem sparseWin (p : Payload) (past : List Payload) (fr : p ∉ past)
    (a : Matrix) (rho : Seed) (pub : Ordinary.Public)
    (e : Aux) (r : Roots) (pad : Pads) (h : Oracle) :
    Wins (patched (template p)) (copier p) past a rho pub e r pad h := by
  simp only [Wins,copyEq,hashAgrees,digestAgrees]
  rw [atPacket _ _ _ _ _ (legalTemplate p _) (inTemplate p)]
  exact ⟨fr,congrArg h (if_pos rfl).symm⟩

theorem sparseBarrier (p : Payload) :
    ¬ (∀ X : Family, Near (template p) X → ¬UniversalWin X) :=
  fun no => no _ (patchedNear _) ⟨copier p,(paid p).1,sparseWin p [] List.not_mem_nil⟩

#print axioms offPacket
#print axioms rareChange
#print axioms actualNear
#print axioms patchedNear
#print axioms sparseBarrier
end
end LatticePost.Barrier
