import RoundLift
import Tapes

/-! A public-key-only experiment. After fixing private coins the
    reduction has only read nodes and returns a frame and signature.
    Its verifier sees the original oracle, with no local overrides. -/
namespace LatticePost.Ordinary
open Classical PointMass ClassicalGame Transform Bounds Forgery
noncomputable section
set_option exponentiation.threshold 42000

open ClassicalStep

abbrev Output := Option (Frame × Signature)
abbrev Reader := Fork.Tree Input Seeds Output

def checkPoint (a : Matrix) (p : Public) (f : Expand) (mu : Digest)
    (s : Signature) : Input :=
  (mu,highDigits (fun r i => mat a s.2.1 r i - action (highTerm p r) (f s.1).val i) s.2.2)

theorem pointEq (a : Matrix) (t : Relation) (f : Expand) (mu : Digest) (s : Signature) :
    point a t f mu s = checkPoint a (compress t) f mu s := by
  unfold point verification
  rw [publicTerm]
  rfl

/-- No recovery test or signing history in this verifier. The challenge
    comparison is on the entire 48-byte seed. -/
def verify (a : Matrix) (p : Public) (f : Expand) (d : DigestFn) (base : Oracle) :
    Output → Bool
  | none => false
  | some (m,s) => decide (ResponseBound s.2.1 ∧ (digits 1536).xs.countP s.2.2 ≤ 55 ∧
      s.1 = base (checkPoint a p f (d m) s))

theorem transfer (a : Matrix) (t : Relation) (f : Expand) (d : DigestFn)
    (past : List Frame) (m : Frame) (s : Signature) (h : Oracle)
    (win : Win past m s (h (point a t f (d m) s))) :
    verify a (compress t) f d h (some (m,s)) = true := by
  rw [pointEq] at win
  exact decide_eq_true win.2

/-- A local trial node is interpreted with private tapes. There is no
    external signing interface in the compiled tree. -/
inductive Script where
  | stop (out : Output)
  | ask (x : Input) (next : Seeds → Script)
  | trial (m : Request) (next : Option Signature → Script)

def mark (accept : Output → Bool) : Script → Test
  | .stop out => .stop (accept out)
  | .ask x k => .ask x fun v => mark accept (k v)
  | .trial m k => .sign m fun o => mark accept (k o)

def readOnly (step : Attempt) : Script → Fork.Coins → Fork.View → Reader
  | .stop out, _, _ => .stop out
  | .ask x k, cs, w => .ask x fun v => readOnly step (k (Fork.reply w x v)) cs w
  | .trial _ _, [], _ => .stop none
  | .trial m k, (u,v)::cs, w =>
      readOnly step (k (step m u v Fork.dummy).1) cs (Fork.update step m u v w)

theorem readCap (step : Attempt) (accept : Output → Bool) (s : Script)
    (cs : Fork.Coins) (w : Fork.View) (q n : Nat) (fit : Fits (mark accept s) q n)
    (base : Oracle) : (Fork.reads base (readOnly step s cs w)).length ≤ q := by
  induction s generalizing q n cs w with
  | stop => exact Nat.zero_le _
  | ask x k ih =>
    rw [mark,Fits] at fit
    rw [readOnly,Fork.reads,List.length_cons]
    have := ih (Fork.reply w x (base x)) cs w _ _ (fit.2 _)
    omega
  | trial m k ih =>
    rw [mark,Fits] at fit
    cases cs with
    | nil => exact Nat.zero_le _
    | cons pair cs =>
      rcases pair with ⟨u,v⟩
      rw [readOnly]
      exact ih _ _ _ _ _ (fit.2 _)

theorem readScore (step : Attempt) (ind : Fork.Independent step)
    (accept : Output → Bool) (s : Script) (base : Oracle)
    (w : Fork.View) (localW : Fork.LocalView w) (q n : Nat) (fit : Fits (mark accept s) q n) :
    score draws.xs seeds.xs step (mark accept s) n (w base) =
      total (Fork.rolls draws.xs seeds.xs n) (fun cs =>
        bit (accept (Fork.run base (readOnly step s cs w)) = true)) := by
  induction s generalizing q n w with
  | stop out =>
    simp only [mark,readOnly,Fork.run,score,bit]
    split <;> simp [constant,Fork.rollSize]
  | ask x k ih =>
    rw [mark,Fits] at fit
    have eq : Fork.reply w x (base x) = w base x := localW _ _ _ rfl
    simp only [mark,score,readOnly,Fork.run,eq]
    exact ih _ _ localW _ _ (fit.2 _)
  | trial m k ih =>
    rw [mark,Fits] at fit
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl _ fit.1)
    | succ n =>
      rw [mark,score,Fork.rolls,Fork.sumFlat]
      apply Fork.eqSum
      intro u
      rw [Fork.sumFlat]
      apply Fork.eqSum
      intro v
      rw [sumMap]
      simp only [readOnly,Nat.add_sub_cancel]
      rw [(ind m u v (w base) Fork.dummy).1]
      exact ih _ (Fork.update step m u v w) (Fork.updateLocal step ind _ _ _ _ localW)
        _ _ (fit.2 _)

#print axioms pointEq
#print axioms transfer
#print axioms readCap
#print axioms readScore

end
end LatticePost.Ordinary
