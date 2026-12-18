import WirePacket

/-!
Deterministic verification facts for the recorded-query argument.
The proof below uses the actual rounded key, unpacking and arbitrary hints.
It does not assume that the underlying unrounded key is uniform.
-/
namespace LatticePost.Logged
open PointMass Classical ClassicalGame Transform Bounds Forgery Stream Wire
open ClassicalStep QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 60000
set_option maxHeartbeats 1000000

def cost (b : Bool) : Int := if b then 1 else 0

theorem bitError (x : Int) (b : Bool) :
    let a := center (523776 * useHint b x - x);
    -(261888+261889*cost b) ≤ a ∧ a ≤ 261888+261889*cost b := by
  intro a
  dsimp only [a]
  cases b with
  | true => exact PointMass.hintDistance x true
  | false =>
    have hh : high x = (x % 8380417 + 261887) / 523776 ∨
        high x = (x % 8380417 + 261887) / 523776 - 16 := by unfold high; omega
    simp only [useHint,cost,center,Bool.false_eq_true,if_false]
    omega

theorem refinedError (t : Relation) (v : Full) (h : Hint) (c : Challenge)
    (r : Row) (i : Index) :
    let d := 462592 + 261889 * cost (h (output r i));
    -d ≤ Forgery.error t v h c r i ∧ Forgery.error t v h c r i ≤ d := by
  intro d
  have small : Bounded (t0 (Recovery.full t) r) 4096 := by intro j; unfold t0; omega
  have e := actionBound _ _ small c i
  have k := bitError (v r i) (h (output r i))
  dsimp only [d,Forgery.error] at *
  omega

def relationPart (a : Matrix) (t : Relation) (z : Response) (c : Challenge)
    (r : Row) (i : Index) : Int :=
  mat a z r i + action (Recovery.full (neg t) r) c.val i

theorem residual (a : Matrix) (t : Relation) (f : Expand) (mu : Digest)
    (s : Signature) (valid : ResponseBound s.2.1) (r : Row) (i : Index) :
    let w := (Ordinary.checkPoint a (Ordinary.compress t) f mu s).2
    let u := (answer a t f mu s).u r i
    (u + relationPart a t s.2.1 (f s.1) r i) % 8380417 =
       (523776 * ((w (output r i)).val : Int)) % 8380417 := by
  intro w u
  have ok := targetOfCheck a (neg t) f mu s (fun _ => s.1) valid rfl
  rw [negNeg] at ok
  have k := ok.2.2 r i
  change ((answer a t f mu s).u r i + mat a s.2.1 r i +
      action (Recovery.full (neg t) r) (f s.1).val i) % 8380417 =
      (523776 * (((point a t f mu s).2 (output r i)).val : Int)) % 8380417 at k
  rw [Ordinary.pointEq,Int.add_assoc] at k
  exact k

theorem pairShell (a : Matrix) (t : Relation) (f g : Expand) (mu nu : Digest)
    (s p : Signature) (sv : ResponseBound s.2.1) (pv : ResponseBound p.2.1)
    (same : (Ordinary.checkPoint a (Ordinary.compress t) f mu s).2 =
            (Ordinary.checkPoint a (Ordinary.compress t) g nu p).2)
    (r : Row) (i : Index) :
    let d := center (relationPart a t s.2.1 (f s.1) r i -
                     relationPart a t p.2.1 (g p.1) r i)
    let b := 925184 + 261889 * (cost (s.2.2 (output r i)) + cost (p.2.2 (output r i)));
    -b ≤ d ∧ d ≤ b := by
  intro d b
  have h := residual a t f mu s sv r i
  have k := residual a t g nu p pv r i
  dsimp only at h k
  rw [same,← k] at h
  have e := refinedError t (verification a t s.2.1 (f s.1)) s.2.2 (f s.1) r i
  have l := refinedError t (verification a t p.2.1 (g p.1)) p.2.2 (g p.1) r i
  dsimp only [d,b,center,Forgery.answer] at *
  cases x : s.2.2 (output r i) <;> cases y : p.2.2 (output r i) <;>
    simp only [x,y,cost,Bool.false_eq_true,if_false,if_true] at * <;> omega

theorem packetFields (a : Matrix) (rho : Seed) (pub : Ordinary.Public)
    (f : Source) (past : Issued Payload) (tag : Byte) (xs : List Byte)
    (ok : packetWin a rho pub f past tag xs) :
    ∃ p s, submission tag xs = some (p,s) ∧ p ∉ atCommitment past (QuantumForgery.commitment a pub (rawExpand f) s) ∧ ResponseBound s.2.1 ∧
      (digits 1536).xs.countP s.2.2 ≤ 55 ∧
      s.1 = rawH f (Ordinary.checkPoint a pub (rawExpand f)
        (rawDigest f (publicBytes rho pub) p) s) := by
  obtain ⟨p,s,dec,w⟩ := (packetIff _ _ _ _ _ _ _).mp ok
  exact ⟨p,s,dec,w.1,w.2.2⟩

def dist (xs : List (Fin 1280)) (u v : Response) : Nat :=
  xs.countP fun i => decide (u i ≠ v i)

theorem triangle (xs : List (Fin 1280)) (z x y : Response) :
    dist xs x y ≤ dist xs z x + dist xs z y := by
  unfold dist
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.countP_cons,decide_eq_true_eq]
    split <;> split <;> split <;> grind

theorem atMostOne {Y : Type} (fits : Y → Response → Prop)
    (sep : ∀ a b u v, fits a u → fits b v → dist (digits 1280).xs u v ≤ 66 → a=b)
    (z : Response) (a b : Y)
    (x : ∃ u, fits a u ∧ dist (digits 1280).xs z u ≤ 33)
    (y : ∃ v, fits b v ∧ dist (digits 1280).xs z v ≤ 33) : a = b := by
  obtain ⟨u,hu,s⟩ := x
  obtain ⟨v,hv,t⟩ := y
  exact sep a b u v hu hv (Nat.le_trans (triangle _ _ _ _) (Nat.add_le_add s t))

#print axioms bitError
#print axioms refinedError
#print axioms residual
#print axioms pairShell
#print axioms packetFields
#print axioms triangle
#print axioms atMostOne
end
end LatticePost.Logged
