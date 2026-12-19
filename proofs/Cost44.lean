import Comparison44

/-! A path certificate for the reduction. The accounting unit for a
    coherent scan is a record comparison, not an elementary gate. -/
namespace LatticePost.Sign44.Security
open Lean.Grind PointMass Classical Hidden Coherent
open Adaptive (avg avgAdd avgSub avgConst avgLe avgSwap avgMul)
noncomputable section
set_option exponentiation.threshold 48000
attribute [local instance] Semiring.natCast
variable {R I : Type} {n : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

def stored (ctx : Context) (e : Entry) : Nat :=
  e.frame.length + (packSig e.sig).length + (inputBytes (address ctx e)).length

def bounded (ctx : Context) (past : Log) : Prop :=
  ∀ e ∈ past, allowed e.sig ∧ stored ctx e ≤ 4443

theorem slot (ctx : Context) (m : Payload) (s : Signature) (good : allowed s) :
    stored ctx (issued m s) ≤ 4443 := by
  have cap : ∀ i, Codec44.capacity i ≤ 1152 := by decide +kernel
  have h := cap m.idx
  simp only [stored,Entry.frame,issued,Recall44.frame,List.length_append,List.length_cons,
    List.length_ofFn,Codec44.lengths.1,sigSize _ good,inputBytes,Wire.octetListEq]
  omega

def Advance (ctx : Context) (t : Full) (m : Payload) (past : Log)
    (z : Bundle) (v : Seeds) :=
  record past m ((propose ctx t m z v).map Prod.snd)

theorem extendLog (ctx : Context) (t : Full) (ht : canonical t) (eq : ctx.pub = compress t)
    (m : Payload) (past : Log) (z : Bundle) (v : Seeds) (good : bounded ctx past) :
    bounded ctx (Advance ctx t m past z v) ∧
      (Advance ctx t m past z v).length ≤ past.length + 1 := by
  unfold Advance
  cases h : propose ctx t m z v with
  | none => exact ⟨good,Nat.le_succ _⟩
  | some pair =>
    obtain ⟨x,s⟩ := pair
    have fit := (proposalPoint ctx t ht eq m z v x s h).2.2
    refine ⟨?_,Nat.le_refl _⟩
    intro e he
    change e ∈ issued m s :: past at he
    rcases List.mem_cons.mp he with rfl|mem
    · exact ⟨fit,slot ctx _ _ fit⟩
    · exact good _ mem

/-- q includes a final read. t counts all private trial draws. The
    parameters slots and scans bound peak log occupancy and aggregate
    records inspected. The final step reserves two scans for checking
    packet membership and retrieving the most recent matching point. -/
def FitsClient (ctx : Context) (slots : Nat) :
    Client b R → Nat → Nat → Nat → Nat → Prop
  | .stop, _, _, _, used => used ≤ slots
  | .send past _, q, _, scans, used =>
      0 < q ∧ used ≤ slots ∧ past.length ≤ used ∧ bounded ctx past ∧ 2*used ≤ scans
  | .read _ next, q, t, scans, used =>
      0 < q ∧ used ≤ slots ∧ used ≤ scans ∧ FitsClient ctx slots next (q-1) t (scans-used) used
  | .see _ _ next, q, t, scans, used =>
      used ≤ slots ∧ ∀ j, FitsClient ctx slots (next j) q t scans used
  | .draw next, q, t, scans, used =>
      0 < t ∧ used < slots ∧ ∀ z v, FitsClient ctx slots (next z v) q (t-1) scans (used+1)

theorem fits (ctx : Context) (col : Full) (ht : canonical col) (eq : ctx.pub = compress col)
    (tree : Search b R) (past : Log) (good : bounded ctx past) {q t slots scans used : Nat}
    (fit : Within q t tree) (size : past.length ≤ used) (room : used+t ≤ slots)
    (pay : 2*q*slots ≤ scans) :
    FitsClient ctx slots (client ctx col tree past) q t scans used := by
  induction tree generalizing past q t scans used with
  | stop => rw [client,FitsClient]; omega
  | submit e =>
    rw [Within] at fit
    rw [client,FitsClient]
    have two := Nat.mul_le_mul_right slots (show 2 ≤ 2*q by omega)
    exact ⟨fit,by omega,size,good,by omega⟩
  | read r next ih =>
    rw [Within] at fit
    rw [client,FitsClient]
    have cut : 2*q*slots = 2*(q-1)*slots + 2*slots := by
      rw [← Nat.add_mul,show 2*(q-1)+2 = 2*q by omega]
    exact ⟨fit.1,by omega,by omega,ih _ good fit.2 size room (by omega)⟩
  | see bs lab next ih =>
    rw [Within] at fit
    rw [client,FitsClient]
    exact ⟨by omega,fun j => ih j _ good (fit j) size room pay⟩
  | attempt m next ih =>
    rw [Within] at fit
    rw [client,FitsClient]
    refine ⟨fit.1,by omega,fun z v => ?_⟩
    have e := extendLog ctx col ht eq m past z v good
    exact ih _ _ e.1 (fit.2 _) (Nat.le_trans e.2 (Nat.succ_le_succ size)) (by omega) pay

theorem planBudget (plan : Plan b R) (a : Matrix) (t : Full) (ok : canonical t) :
    let p := compress t
    let ctx := plan.ctx a p
    FitsClient ctx (2^128) (client ctx t (plan.strategy a p) []) (2^128) (2^128) (2^257) 0 :=
  fits _ _ ok rfl _ [] (by simp [bounded]) (plan.fit a _) (Nat.le_refl _)
    (by decide +kernel) (by decide +kernel)

theorem logBits : 4443*8*2^128 < 2^144 := by decide +kernel

#print axioms slot
#print axioms fits
#print axioms planBudget
#print axioms logBits
end
end LatticePost.Sign44.Security
