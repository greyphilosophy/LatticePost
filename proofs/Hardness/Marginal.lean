import Hardness.Claim
/-! Compare the actual LatticePost verifier with any rule that computes
    a challenge-table address before the table lookup. Nothing here assumes
    that different packets have independent acceptance events. -/
namespace LatticePost.Barrier
open PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded Stream Wire
noncomputable section
set_option exponentiation.threshold 66000
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
abbrev Route := Wide.Msg → Signature → Input
abbrev Body := ClassicalGame.Vector × Hint
abbrev DigestMap := Payload → Digest
abbrev Check := List Payload → Byte → List Byte → Oracle → Prop

def actual (a : Matrix) (pub : Ordinary.Public) (f : Expand) : Route :=
  fun m s => Ordinary.checkPoint a pub f m.mu s

def message (d : DigestMap) (p : Payload) : Wide.Msg :=
  ⟨p.idx,lo (asFrame p),d p⟩

def accepts (X : Route) (d : DigestMap) : Check := fun past tag xs h =>
  match submission tag xs with
  | none => False
  | some (p,s) => p ∉ past ∧ s.1 = h (X (message d p) s)

def eligible (past : List Payload) (tag : Byte) (xs : List Byte) : Prop :=
  match submission tag xs with
  | none => False
  | some (p,_) => p ∉ past

theorem atPacket (X : Route) (d : DigestMap) (past : List Payload)
    (p : Payload) (s : Signature) (ok : allowed s) (box : inside (asFrame p) s.2.1)
    (h : Oracle) :
    accepts X d past (code p.idx) (packSig s) h ↔
      p ∉ past ∧ s.1 = h (X (message d p) s) := by
  rw [accepts,(submissionIff _ _ _ _).mpr ⟨rfl,ok,rfl,box⟩]

def fixedDigest (e : Aux) (rho : Seed) (pub : Ordinary.Public) : DigestMap :=
  fun p => digest e rho pub (asFrame p)

-- The countermodel uses the original fresh-message rule, which excludes
-- every attempted payload. Wire.packetWin tracks issued verification points.
def attemptWin (a : Matrix) (rho : Seed) (pub : Ordinary.Public) (src : Source)
    (past : List Payload) (tag : Byte) (xs : List Byte) : Prop :=
  ∃ p s, submission tag xs = some (p,s) ∧ p ∉ past ∧ Wire.wins a rho pub src [] p s

theorem emptyHistory (a : Matrix) (rho : Seed) (pub : Ordinary.Public) (src : Source)
    (tag : Byte) (xs : List Byte) :
    attemptWin a rho pub src [] tag xs ↔ packetWin a rho pub src [] tag xs := by
  simp only [attemptWin,packetIff,List.not_mem_nil,not_false_eq_true,true_and]

theorem freshImpliesWire (a : Matrix) (rho : Seed) (pub : Ordinary.Public) (src : Source)
    (past : List Payload) (issued : Issued Payload)
    (logged : ∀ p c, (p,c) ∈ issued → p ∈ past) (tag : Byte) (xs : List Byte)
    (win : attemptWin a rho pub src past tag xs) :
    packetWin a rho pub src issued tag xs := by
  obtain ⟨p,s,sub,fresh,w⟩ := win
  apply (packetIff _ _ _ _ _ _ _).mpr
  refine ⟨p,s,sub,?_,w.2⟩
  exact fun hit => fresh (logged p _ ((atCommitment_iff _ _ _).mp hit))

theorem genuine (a : Matrix) (rho : Seed) (pub : Ordinary.Public)
    (e : Aux) (r : Roots) (pad : Pads) (past : List Payload)
    (tag : Byte) (xs : List Byte) (h : Oracle) :
    attemptWin a rho pub (external e r pad h) past tag xs ↔
      accepts (actual a pub (expansion e)) (fixedDigest e rho pub) past tag xs h := by
  rw [attemptWin,accepts]
  cases hs : submission tag xs with
  | none => simp
  | some ps =>
    obtain ⟨p,s⟩ := ps
    obtain ⟨_,valid,_,box⟩ := (submissionIff _ _ _ _).mp hs
    constructor
    · rintro ⟨_,_,eq,fr,w⟩
      cases eq
      simp only [Wire.wins,digestAgrees,hashAgrees,expansionAgrees] at w
      exact ⟨fr,w.2.2.2.2⟩
    · rintro ⟨fr,eq⟩
      refine ⟨p,s,rfl,fr,by simp [atCommitment],box,valid.1,valid.2,?_⟩
      simp only [digestAgrees,hashAgrees,expansionAgrees]
      exact eq

def indicator (P : Prop) : Nat := if P then 1 else 0
theorem single (v : Seeds) :
    total seeds.xs (fun y => indicator (v = y)) = 1 := by
  apply Nat.le_antisymm
  · apply atMostOne seeds.xs seeds.once
    · intro x; unfold indicator; split <;> omega
    · intro x y hx hy
      by_cases a : v = x
      · by_cases b : v = y
        · exact a.symm.trans b
        · simp [indicator,b] at hy
      · simp [indicator,a] at hx
  · have z := termLe seeds.xs (fun y => indicator (v = y)) (seeds.all v)
    simpa only [indicator,if_true] using z

-- The same law still holds under arbitrary nonnegative integer weights
-- determined by replies at a list of previously inspected, other addresses.
theorem freshCount (seen : List Input) (w : Oracle → Nat) (loc : Local seen w)
    (x : Input) (unseen : x ∉ seen) (v : Seeds) :
    2^384 * ClassicalGame.weighted tables.xs w (fun h => indicator (v = h x)) =
      total tables.xs w := by
  have z := exchangeCount tables seeds seen w loc x unseen
    (fun y _ => indicator (v = y))
  simp only [constant,single,ClassicalGame.weighted,Nat.mul_one] at z
  rw [← z,ClassicalGame.weighted,scaleL]
  apply congrArg (total tables.xs)
  funext h
  rw [show seeds.xs.length = 2^384 from seeds.size]
  ac_rfl

theorem lookupCount (x : Input) (v : Seeds) :
    2^384 * total tables.xs (fun h => indicator (v = h x)) = tables.xs.length := by
  have z := freshCount [] (fun _ => 1) (by intro _ _ _; rfl) x (by simp) v
  simpa only [ClassicalGame.weighted,Nat.one_mul,constant,Nat.mul_one] using z

def count (P : Oracle → Prop) := total tables.xs (fun h => indicator (P h))

def FixedLaw (C : Check) : Prop :=
  ∀ past tag xs, 2^384 * count (C past tag xs) =
    if eligible past tag xs then tables.xs.length else 0

theorem fixedLaw (X : Route) (d : DigestMap) : FixedLaw (accepts X d) := by
  intro past tag xs
  unfold accepts count eligible
  cases hx : submission tag xs with
  | none => simp [indicator,constant]
  | some ps =>
    obtain ⟨p,s⟩ := ps
    by_cases fr : p ∉ past
    · simpa only [fr,not_false_eq_true,true_and,if_true] using lookupCount (X (message d p) s) s.1
    · simp [fr,indicator,constant]

theorem equalCounts (X Y : Route) (d : DigestMap) (past : List Payload)
    (tag : Byte) (xs : List Byte) :
    count (accepts X d past tag xs) = count (accepts Y d past tag xs) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^384 by decide +kernel)
  rw [fixedLaw X d past tag xs,fixedLaw Y d past tag xs]

theorem sameAsAttempt (a : Matrix) (rho : Seed) (pub : Ordinary.Public)
    (e : Aux) (r : Roots) (pad : Pads) (X : Route) (past : List Payload)
    (tag : Byte) (xs : List Byte) :
    count (fun h => attemptWin a rho pub (external e r pad h) past tag xs) =
      count (accepts X (fixedDigest e rho pub) past tag xs) := by
  simp only [genuine]
  exact equalCounts _ _ _ _ _ _

theorem noHistoryCounts (a : Matrix) (rho : Seed) (pub : Ordinary.Public)
    (e : Aux) (r : Roots) (pad : Pads) (X : Route) (tag : Byte) (xs : List Byte) :
    count (fun h => packetWin a rho pub (external e r pad h) [] tag xs) =
      count (accepts X (fixedDigest e rho pub) [] tag xs) := by
  simp only [← emptyHistory]
  exact sameAsAttempt _ _ _ _ _ _ _ _ _ _

#print axioms emptyHistory
#print axioms freshImpliesWire
#print axioms noHistoryCounts
#print axioms genuine
#print axioms freshCount
#print axioms fixedLaw
#print axioms sameAsAttempt
end
end LatticePost.Barrier
