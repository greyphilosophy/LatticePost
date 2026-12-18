import Hardness.Shared
/-! A fixed-query counterexample for the comparison verifier only.
    The initial response and hint bytes work because of the new public
    label, which never uses the returned challenge to select its address. -/
namespace LatticePost.Barrier
open PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded Stream Wire
noncomputable section
set_option exponentiation.threshold 66000
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

def template (p : Payload) : Body := (lo (asFrame p),fun _ => false)

theorem inTemplate (p : Payload) : inside (asFrame p) (template p).1 := by
  intro j
  have pos := (Wide.sizes (asFrame p).idx).1
  change lo (asFrame p) j ≤ lo (asFrame p) j ∧
    lo (asFrame p) j < lo (asFrame p) j + (Wide.width (asFrame p).idx : Int)
  omega

theorem legalTemplate (p : Payload) (v : Seeds) : allowed (v,template p) := by
  refine ⟨boxBound _ _ (inTemplate p),?_⟩
  change (digits 1536).xs.countP (fun _ => false) ≤ 55
  simp

def independent (X : Route) :=
  ∀ (m : Wide.Msg) (b : Body) (v u : Seeds), X m (v,b) = X m (u,b)

theorem oneLookup {X : Route} (ind : independent X) (D : DigestMap)
    (past : List Payload) (p : Payload) (fr : p ∉ past) :
    ∃ x : Input, ∀ h : Oracle,
      accepts X D past (code p.idx) (packSig (h x,template p)) h := by
  let zero : Seeds := fun _ => 0
  refine ⟨X (message D p) (zero,template p),?_⟩
  intro h
  rw [atPacket _ _ _ _ _ (legalTemplate p _) (inTemplate p)]
  exact ⟨fr,congrArg h (ind _ _ _ _).symm⟩

-- Byte-copy model. The program contains literal suffixes and a tag.
-- It uses precisely three reads and no signing attempts or private data.
structure Copier where
  messageSuffix : List Byte
  digits : List Byte
  tag : Byte
  packetSuffix : List Byte

def runCopy (c : Copier) (pk : List Byte) (f : Source) : Byte × List Byte :=
  let firstReply := Stream.take (f (false,pk)) 64
  let secondReply := Stream.take (f (false,firstReply ++ c.messageSuffix)) 64
  let thirdReply := Stream.take (f (false,secondReply ++ c.digits)) 48
  (c.tag,thirdReply ++ c.packetSuffix)

def copier (p : Payload) : Copier where
  messageSuffix := [0,0] ++ framed p
  digits := octetList 768 (bodyDigits (template p))
  tag := code p.idx
  packetSuffix := octetList 3200 (fields (template p).1) ++ packHint (template p).2

theorem copyEq (p : Payload) (pk : List Byte) (f : Source) :
    runCopy (copier p) pk f =
      (code p.idx,packSig (rawH f (rawDigest f pk p,bodyDigits (template p)),template p)) := by
  simp only [runCopy,copier,Stream.take,rawH,rawDigest,messageBytes,challengeBytes,
    List.append_assoc,packSig]

def Wins (X : Family) (c : Copier) (past : List Payload) (a : Matrix) (rho : Seed)
    (pub : Ordinary.Public) (e : Aux) (r : Roots) (pad : Pads) (h : Oracle) : Prop :=
  let out := runCopy c (publicBytes rho pub) (external e r pad h)
  accepts (X a pub (expansion e)) (fixedDigest e rho pub) past out.1 out.2 h

theorem easy (p : Payload) (past : List Payload) (fr : p ∉ past)
    (a : Matrix) (rho : Seed) (pub : Ordinary.Public)
    (e : Aux) (r : Roots) (pad : Pads) (h : Oracle) :
    Wins exampleSystem (copier p) past a rho pub e r pad h := by
  simp only [Wins,copyEq,hashAgrees,digestAgrees]
  rw [atPacket _ _ _ _ _ (legalTemplate p _) (inTemplate p)]
  exact ⟨fr,rfl⟩

theorem allTables (p : Payload) (past : List Payload) (fr : p ∉ past)
    (a : Matrix) (rho : Seed) (pub : Ordinary.Public)
    (e : Aux) (r : Roots) (pad : Pads) :
    count (Wins exampleSystem (copier p) past a rho pub e r pad) = tables.xs.length := by
  simp only [count,indicator,easy p past fr,if_true,constant,Nat.mul_one]

-- Every mapped byte is charged. This comparison model is a simple byte
-- copier, not the fixed quantum circuit interpreter in Claim.lean.
def Copier.stored (c : Copier) :=
  c.messageSuffix.length + c.digits.length + 1 + c.packetSuffix.length
def Copier.moved (c : Copier) :=
  1952 + (64+c.messageSuffix.length) + (64+c.digits.length) +
    (1+48+c.packetSuffix.length) + (64+64+48)
-- One unit per bit of literals loaded or bytes moved bit by bit,
-- plus four dispatches. Each outside call costs the project rate.
def Copier.local (c : Copier) := 8*(c.stored+c.moved)+4
def Copier.cost (c : Copier) := FullColumn.original c.local 3 0

def fitsCopy (c : Copier) : Prop :=
  64+c.messageSuffix.length ≤ 65535 ∧ 64+c.digits.length = 832 ∧
  48+c.packetSuffix.length = 3309 ∧ c.cost ≤ 2^128

theorem sizes (p : Payload) :
    (copier p).messageSuffix.length = 39 + capacity p.idx ∧
    (copier p).digits.length = 768 ∧ (copier p).packetSuffix.length = 3261 := by
  have valid := legalTemplate p (fun _ => 0)
  have n := sigSize _ valid
  simp only [copier,packSig,List.length_append,List.length_ofFn,framed,labelSize,
    List.length_cons,List.length_nil,octetListEq] at n ⊢
  exact ⟨by omega,trivial,by omega⟩

theorem paid (p : Payload) : fitsCopy (copier p) ∧ (copier p).cost < 2^24 := by
  obtain ⟨x,y,z⟩ := sizes p
  have cap := (lengths p.idx).2.2
  unfold fitsCopy Copier.cost FullColumn.original Copier.local Copier.stored Copier.moved
  omega

def fixedMessage : Payload := ⟨0,fun _ => 0⟩

theorem explicitCost :
    (copier fixedMessage).stored = 4229 ∧
    (copier fixedMessage).moved = 6533 ∧ (copier fixedMessage).cost = 12669012 := by
  obtain ⟨x,y,z⟩ := sizes fixedMessage
  have cap : capacity fixedMessage.idx = 160 := rfl
  unfold Copier.cost FullColumn.original Copier.local Copier.stored Copier.moved
  omega

-- The same output program is fixed before all coins, all keys and all tables.
def UniversalWin (X : Family) : Prop :=
  ∃ c, fitsCopy c ∧ ∀ a rho pub e r pad h, Wins X c [] a rho pub e r pad h

theorem anyMessage (p : Payload) : UniversalWin exampleSystem :=
  ⟨copier p,(paid p).1,easy p [] (List.not_mem_nil)⟩

theorem universalWin : UniversalWin exampleSystem := anyMessage fixedMessage

theorem barrier : ¬ (∀ X : Family, Shared X → ¬UniversalWin X) :=
  fun hypothetical => hypothetical exampleSystem exampleShared universalWin

theorem missingProperty (P : Family → Prop)
    (sufficesFor : ∀ X, Shared X → P X → ¬UniversalWin X) :
    ¬P exampleSystem := fun h => sufficesFor _ exampleShared h universalWin

#print axioms oneLookup
#print axioms allTables
#print axioms paid
#print axioms explicitCost
#print axioms universalWin
#print axioms barrier
end
end LatticePost.Barrier
