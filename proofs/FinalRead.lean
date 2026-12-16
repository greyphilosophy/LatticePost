import PolynomialTarget

/-! The final request uses one expansion and one read of the base oracle.
    An overlay can change what the verifier sees. The polynomial judge
    always uses the original reply at the submitted point. -/
namespace LatticePost.Direct
open Classical PointMass ClassicalGame Transform Bounds Forgery Fork Fork.Ideal
noncomputable section
set_option exponentiation.threshold 30000

variable {q f : Nat}
attribute [local irreducible] decode

def offer (a : Matrix) (b : Relation) (y : Output) (d : DigestFn)
    (past : List Frame) (m : Frame) (sig : Signature) (replySeed : Seeds) : Option Offer :=
  if Win past m sig replySeed ∧ matching d past (d m) = none then
    some (answer a (neg b) (fun _ => encodeWord y) (d m) sig,y)
  else none

def finalPlan (a : Matrix) (b : Relation) (d : DigestFn) (past : List Frame)
    (out : Submission) (w : View) : Option Frame → Plan (q+1) (f+1)
  | none => .stop none
  | some m => .expand out.2.1 fun y =>
    let x := point a (neg b) (fun _ => encodeWord y) (d m) out.2
    .read x fun v => .stop (offer a b y d past m out.2 (reply w x v))

theorem answerLocal (a : Matrix) (b : Relation) (g : Map49)
    (mu : Digest) (sig : Signature) :
    answer a (neg b) (fun _ => encodeWord (g sig.1)) mu sig =
      answer a (neg b) (expansion g) mu sig := rfl

theorem pointLocal (a : Matrix) (b : Relation) (g : Map49)
    (mu : Digest) (sig : Signature) :
    point a (neg b) (fun _ => encodeWord (g sig.1)) mu sig =
      point a (neg b) (expansion g) mu sig := rfl

theorem matchingWord (g : Map49) (s t : Seeds) :
    expansion g s = expansion g t ↔ g t = g s := by
  constructor
  · intro h
    exact ((faithful g s t).mp (congrArg polynomial h)).symm
  · intro h
    exact congrArg encodeWord h.symm

def score (a : Matrix) (b : Relation) (g : Map49) (h : Oracle)
    (seen : Input → Bool) (p : Plan q f) :=
  Bridge.eval h g seen (Bridge.project (judge a b) p)

private theorem selectedAnswer (a : Matrix) (b : Relation) (g : Map49) (h : Oracle)
    (u : Input → Bool) (sig : Signature) (mu : Digest) (bound : ResponseBound sig.2.1) :
    let ans := answer a (neg b) (expansion g) mu sig
    let x := point a (neg b) (expansion g) mu sig
    score a b g h (Bridge.mark u x)
      (.stop (q := q) (f := f) (some (ans,g sig.1))) =
    flag a b (expansion g) h (some ans) := by
  let ans := answer a (neg b) (expansion g) mu sig
  let x := point a (neg b) (expansion g) mu sig
  have atX : ans.input = x := rfl
  have ok := targetOfCheck a b (expansion g) mu sig (fun _ => sig.1) bound rfl
  have adm : Admissible a b (ans,g sig.1) := ok
  have iff : Target a b (expansion g) h ans ↔ g (h x) = g sig.1 := by
    exact ⟨fun yes => (matchingWord g sig.1 (h x)).mp yes.1,
      fun yes => ⟨(matchingWord g sig.1 (h x)).mpr yes,ok.2⟩⟩
  change score a b g h (Bridge.mark u x) (.stop (q := q) (f := f) (some (ans,g sig.1))) =
    flag a b (expansion g) h (some ans)
  by_cases e : g (h x) = g sig.1 <;>
    simp [score,Bridge.project,judge,adm,Bridge.eval,atX,Bridge.mark,flag,validAnswer,iff,e,bit]

theorem finalEq (a : Matrix) (b : Relation) (g : Map49) (h : Oracle) (d : DigestFn)
    (past : List Frame) (out : Submission) (w : View) (u : Input → Bool) (m : Option Frame)
    (cs : Coins) :
    score a b g h u (finalPlan (q := q) (f := f) a b d past out w m) =
    flag a b (expansion g) h
      (run h (freeze (simulate a (Recovery.full (neg b)) (expansion g))
        (terminal a b (expansion g) d past out m) cs w)) := by
  cases m with
  | none => simp [score,finalPlan,Bridge.project,Bridge.eval,freeze,terminal,run,flag,validAnswer,bit]
  | some m =>
    let x := point a (neg b) (expansion g) (d m) out.2
    let v := reply w x (h x)
    have e : (answer a (neg b) (expansion g) (d m) out.2).input = x := rfl
    change score a b g h (Bridge.mark u x)
      (.stop (q := q) (f := f) (offer a b (g out.2.1) d past m out.2 v)) =
      flag a b (expansion g) h (atPoint x (propose a b (expansion g) d past m out.2 v))
    by_cases win : Win past m out.2 v ∧ matching d past (d m) = none
    · rw [offer,propose,if_pos win,if_pos win,answerLocal,atPoint,if_pos e]
      exact selectedAnswer a b g h u out.2 (d m) win.1.2.1
    · simp [offer,propose,win,score,Bridge.project,Bridge.eval,atPoint,flag,validAnswer,bit]

#print axioms answerLocal
#print axioms pointLocal
#print axioms matchingWord
#print axioms finalEq

end
end LatticePost.Direct
