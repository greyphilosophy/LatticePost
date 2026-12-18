import WirePacket

/-! Conditional correctness only. A legitimate signer already holds the private
    witness and a mask satisfying the two hypotheses. The proofs quantify over
    alternative outcomes at one signing event. They assert no preparation cost. -/
namespace LatticePost.ResponseCost
open PointMass Classical ClassicalGame Transform Bounds Forgery Stream Wire
open ClassicalStep QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 60000
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem widths : (∀ i : Wide.Index, 1655 + 392 ≤ Wide.width i) ∧
    Wide.width 0 = 523699 + 392 := by decide +kernel

def Interior (m : Wide.ForgeryGame.Frame) (y : Response) : Prop :=
  ∀ i, lo m i + 196 ≤ y i ∧ y i + 196 < lo m i + (Wide.width m.idx : Int)

def Central (a : Matrix) (y : Response) : Prop :=
  ∀ r i, -60000 ≤ lowPart (mat a y r i) ∧ lowPart (mat a y r i) ≤ 60000

theorem stay (m : Wide.ForgeryGame.Frame) (y : Response) (h : Interior m y)
    (sk : Secrets) (c : Challenge) : inside m (respond y sk c) := by
  intro i
  have e : -196 ≤ delta sk c i ∧ delta sk c i ≤ 196 := actionSmall _ (sk.first _) _ _
  have := h i
  unfold respond
  omega

private theorem formula (a : Int) : high a = if a % 8380417 > 8118528 then 0
    else (a % 8380417 + 261887) / 523776 := by unfold high; split <;> omega

theorem keep (a b : Int) (h : -60000 ≤ lowPart a ∧ lowPart a ≤ 60000)
    (e : -200900 ≤ b ∧ b ≤ 200900) : high (a+b) = high a := by
  have carry : (a+b) % 8380417 = a % 8380417 + b ∨
      (a+b) % 8380417 = a % 8380417 + b - 8380417 ∨
      (a+b) % 8380417 = a % 8380417 + b + 8380417 := by
    have c : (a+b) / 8380417 = a / 8380417 ∨
        (a+b) / 8380417 = a / 8380417 + 1 ∨
        (a+b) / 8380417 = a / 8380417 - 1 := by omega
    rcases c with c|c|c <;> omega
  simp only [lowPart,formula] at h ⊢
  rcases carry with c|c|c <;> split at h <;> split at h <;> split <;> omega

private theorem splitRoll (x y z : Signed) (e : ∀ i, x i = y i + z i) (n : Nat)
    (i : Index) : roll x n i = roll y n i + roll z n i := by
  induction n generalizing i with
  | zero => exact e i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp only [roll,turn,Fin.cases_zero,ih]; omega
    | succ j => exact ih j.castSucc

private theorem splitAction (t : Full) (r : Row) (ts : List Term) (i : Index) :
    action (t r) ts i = action (Forgery.rounded t r) ts i + action (t0 t r) ts i := by
  have e : ∀ i, t r i = Forgery.rounded t r i + t0 t r i := by intro j; unfold Forgery.rounded t0; omega
  induction ts with
  | nil => simp [action]
  | cons x xs ih =>
    have := splitRoll _ _ _ e x.1.val i
    simp only [action,ih]; split <;> omega

def noHints : Hint := fun _ => false

theorem sameHigh (a : Matrix) (x : Witness) (y : Response) (h : Central a y)
    (c : Challenge) (r : Row) (i : Index) :
    high (verification a (Recovery.sampleRelation a x) (respond y (Recovery.secrets x) c) c r i)
      = high (mat a y r i) := by
  let sk := Recovery.secrets x
  let t := relation a sk
  have hz := congrFun (congrFun (residualEq a sk y c) r) i
  have he := actionSmall _ (sk.second r) c i
  have ht : Bounded (t0 t r) 4096 := by intro j; unfold t0; omega
  have hv := actionBound _ _ ht c i
  have su := splitAction t r c.val i
  let b := -action (sk.s2 r) c.val i + action (t0 t r) c.val i
  have hb : -200900 ≤ b ∧ b ≤ 200900 := by unfold b; omega
  rw [verification,Recovery.fullSample]
  refine Eq.trans ?_ (keep (mat a y r i) b (h r i) hb)
  change high (mat a (respond y sk c) r i - action (Forgery.rounded t r) c.val i) = _
  change (mat a y r i - action (sk.s2 r) c.val i) % 8380417 =
    (mat a (respond y sk c) r i - action (t r) c.val i) % 8380417 at hz
  unfold high b
  omega

theorem samePoint (a : Matrix) (x : Witness) (y : Response) (h : Central a y)
    (f : Expand) (mu : Digest) (v : Seeds) :
    Ordinary.checkPoint a (Ordinary.compress (Recovery.sampleRelation a x)) f mu
       (v, respond y (Recovery.secrets x) (f v), noHints) =
      (mu, highDigits (mat a y) noHints) := by
  rw [← Ordinary.pointEq]
  unfold point
  apply congrArg (Prod.mk mu)
  funext j
  let r : Row := ⟨j.val/256,by omega⟩
  let i : Index := ⟨j.val%256,by omega⟩
  have ej : j = output r i := by apply Fin.ext; simp only [output,r,i]; omega
  rw [ej]
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [readDigit,readDigit]
  exact sameHigh a x y h (f v) r i

theorem noneUsed : (digits 1536).xs.countP noHints ≤ 55 := by
  have z (xs : List (Fin 1536)) : xs.countP noHints = 0 := by
    induction xs with
    | nil => rfl
    | cons b bs ih => simp [ih,noHints] at *
  rw [z]; decide

theorem signedPacket (a : Matrix) (x : Witness) (y : Response) (p : Payload)
    (h : Central a y) (box : Interior (asFrame p) y) (rho : Seed) (src : Source)
    (past : Issued Payload) (fresh : ∀ c, p ∉ atCommitment past c) :
    let pub := Ordinary.compress (Recovery.sampleRelation a x)
    let mu := rawDigest src (publicBytes rho pub) p
    let v := rawH src (mu,highDigits (mat a y) noHints)
    let s : Signature := (v,respond y (Recovery.secrets x) (rawExpand src v),noHints)
    (packSig s).length = 3309 ∧ submission (code p.idx) (packSig s) = some (p,s) ∧
      packetWin a rho pub src past (code p.idx) (packSig s) := by
  intro pub mu v s
  have z : inside (asFrame p) s.2.1 := stay _ _ box _ _
  have valid : allowed s := ⟨boxBound _ _ z,noneUsed⟩
  refine ⟨sigSize s valid, (submissionIff _ _ _ _).mpr ⟨rfl,valid,rfl,z⟩,p,s,rfl,rfl,
    fresh _,z,valid.1,valid.2,?_⟩
  exact congrArg (rawH src) (samePoint a x y h (rawExpand src) mu v).symm

#print axioms widths
#print axioms stay
#print axioms keep
#print axioms sameHigh
#print axioms samePoint
#print axioms noneUsed
#print axioms signedPacket
end
end LatticePost.ResponseCost
