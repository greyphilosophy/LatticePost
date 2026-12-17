import Theorem3

/-! Regression checks for the mathematical game, independent of byte encodings. -/
namespace LatticePost.Forgery
open ClassicalGame PointMass Transform Bounds
open Classical
noncomputable section
set_option exponentiation.threshold 30000

namespace Checks

def ones (b : Profile) : Frame :=
  ⟨b,fun _ => half b,fun _ => by cases b <;> simp [half]⟩

def sample (v : Seeds) : Signature := (v,fun _ => 1,fun _ => false)

/-- The same response decodes to different messages in all three profiles. -/
theorem profiles (v : Seeds) :
    (∀ b, decode b (sample v).2.1 = some (ones b)) ∧ ones .bytes160 ≠ ones .bytes413 := by
  constructor
  · intro b
    apply decodeBox (ones b)
    intro i
    cases b <;> simp [origin,ones,half,sample,width]
  · intro e
    have : Profile.bytes160 = .bytes413 := congrArg Frame.profile e
    contradiction

theorem zeroGap (b : Profile) : decode b (fun _ => 0) = none := by
  unfold decode
  split
  · rename_i h
    exact False.elim ((h 0).1 rfl)
  · rfl

attribute [local irreducible] decode

/-- After *any* result of a signing request, including (512,none), even
    a matching final challenge reply cannot make the same frame fresh. -/
theorem replay (a : Matrix) (t : Relation) (f : Expand) (d : DigestFn)
    (past : List Frame) (m : Frame) (out : Submission)
    (decoded : decode out.1 out.2.2.1 = some m) :
    client a t f d .forgery past (.sign m (fun _ _ => .submit out)) =
      .request (request d m) (fun _ _ =>
        .query (point a t f (d m) out.2) (fun _ => .stop false)) := by
  simp only [client,decoded,finish]
  apply congrArg (Client.request (request d m))
  funext i o
  apply congrArg (Client.query _)
  funext v
  apply congrArg Client.stop
  rw [← Bool.not_eq_true,gradeForgery]
  exact fun h => h.1 (List.mem_cons_self ..)

private theorem weight (v : Seeds) : (digits 1536).xs.countP (sample v).2.2 ≤ 55 := by
  have zero (xs : List (Fin 1536)) : xs.countP (fun _ => false) = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  exact Nat.le_trans (Nat.le_of_eq (zero _)) (by decide)

private theorem small (v : Seeds) : ResponseBound (sample v).2.1 := by
  intro i
  change (-524091 : Int) ≤ 1 ∧ (1 : Int) ≤ 524091
  decide

/-- Even if an earlier request has exactly the same digest, a win on
    the other profile is fresh. A collision counts once in the split. -/
theorem sameDigest (a : Matrix) (b : Relation) (f : Expand) (mu : Digest)
    (v : Seeds) (base : Oracle) :
    let result := fun e =>
      grade a (neg b) f (fun _ => mu) e [ones .bytes160] (ones .bytes413) (sample v) v
    result .forgery = true ∧ result .collision = true ∧ result (.target b base) = false := by
  have ne := (profiles v).2
  have win : Win [ones .bytes160] (ones .bytes413) (sample v) v :=
    ⟨by simp [Ne.symm ne],small v,weight v,rfl⟩
  have col : Collision (fun _ => mu) (ones .bytes160,ones .bytes413) := ⟨ne,rfl⟩
  simp [grade,win,evidence,matching,judge,col]

/-- A fixed oracle returning the submitted seed makes the fresh branch
    attainable. The self-target equation is checked against that oracle. -/
theorem noHistory (a : Matrix) (b : Relation) (f : Expand) (d : DigestFn) (v : Seeds) :
    let result := fun e => grade a (neg b) f d e [] (ones .bytes413) (sample v) v
    result .forgery = true ∧ result .collision = false ∧
      result (.target b (fun _ => v)) = true := by
  have win : Win [] (ones .bytes413) (sample v) v := ⟨by simp,small v,weight v,rfl⟩
  have ok := targetOfCheck a b f (d (ones .bytes413)) (sample v) (fun _ => v) (small v) rfl
  simp [grade,win,evidence,matching,judge,ok]

/-- A fresh decoded frame cannot compensate for either a wrong seed
    or a hint vector above the verifier's weight limit. -/
theorem finalGuards (a : Matrix) (t : Relation) (f : Expand) (d : DigestFn)
    (past : List Frame) (m : Frame) (s : Signature) (v : Seeds)
    (bad : s.1 ≠ v ∨ 55 < (digits 1536).xs.countP s.2.2) :
    grade a t f d .forgery past m s v = false := by
  rw [← Bool.not_eq_true,gradeForgery]
  intro win
  exact bad.elim (fun ne => ne win.2.2.2) (fun lt => Nat.not_lt_of_ge win.2.2.1 lt)

/-- The strategy may use the attempt count and signature to make a final
    adaptive read. The verifier needs the extra query in Theorem 1. -/
def adaptive (f : Expand) (d : DigestFn) (m : Frame)
    (ask : Nat → Option Signature → Input) (next : Seeds → Submission) : Game 1 1 where
  challenge := f
  digest _ _ := d
  strategy _ _ := .sign m (fun i o => .query (ask i o) (fun v => .submit (next v)))
  budget _ _ := by
    rw [Budget]
    refine ⟨by decide,fun i o => ?_⟩
    rw [Budget]
    exact ⟨by decide,fun _ => True.intro⟩

theorem oneOfEach (f : Expand) (d : DigestFn) (m : Frame)
    (ask : Nat → Option Signature → Input) (next : Seeds → Submission) :
    let gs := [adaptive f d m ask next]
    claimed (total gs honestCount * 8380417^1536 -
      (advantage gs + total gs collisionCount * 9^2816 + total gs targetCount * 9^2816))
      (trials gs * 8380417^1536) 264192 :=
  classicalForgery [adaptive f d m ask next] (Nat.zero_lt_succ 0)

#print axioms profiles
#print axioms zeroGap
#print axioms replay
#print axioms sameDigest
#print axioms noHistory
#print axioms finalGuards
#print axioms oneOfEach

end Checks

end
end LatticePost.Forgery
