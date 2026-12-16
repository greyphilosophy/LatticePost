import Solver

/-! Keep the candidate answer at terminal nodes. Scoring it under the
original table recovers exactly the Section 7 target experiment. -/
namespace LatticePost.Fork
open ClassicalGame PointMass ClassicalStep
open Classical
noncomputable section
open Transform Bounds Forgery
set_option exponentiation.threshold 30000

inductive Program where
  | halt
  | last (x : Input) (k : Seeds → Option Answer)
  | ask (x : Input) (k : Seeds → Program)
  | trial (m : Request) (k : Option Signature → Program)

def atPoint (x : Input) : Option Answer → Option Answer
  | none => none
  | some s => if s.input = x then some s else none

theorem atPointEq (x : Input) (o : Option Answer) (s : Answer) (e : atPoint x o = some s) :
    s.input = x := by
  cases o with
  | none => contradiction
  | some t =>
    rw [atPoint] at e
    split at e
    · cases e; assumption
    · contradiction

def check (a : Matrix) (b : Relation) (f : Expand) (base : Oracle) : Program → Test
  | .halt => .stop false
  | .last x k => .ask x fun v =>
    .stop (validAnswer a b f base (atPoint x (k v))).isSome
  | .ask x k => .ask x fun v => check a b f base (k v)
  | .trial m k => .sign m fun o => check a b f base (k o)

def propose (a : Matrix) (b : Relation) (f : Expand) (d : DigestFn) (past : List Frame)
    (m : Frame) (s : Signature) (v : Seeds) : Option Answer :=
  if Win past m s v ∧ matching d past (d m) = none then
    some (answer a (neg b) f (d m) s)
  else none

theorem proposeEq (a : Matrix) (b : Relation) (f : Expand) (d : DigestFn) (past : List Frame)
    (m : Frame) (s : Signature) (v : Seeds) (base : Oracle) :
    (validAnswer a b f base (atPoint (point a (neg b) f (d m) s)
      (propose a b f d past m s v))).isSome =
    grade a (neg b) f d (.target b base) past m s v := by
  by_cases win : Win past m s v
  · cases e : matching d past (d m) with
    | some old => simp [grade,win,propose,evidence,e,judge,atPoint,validAnswer]
    | none =>
      have eq : (answer a (neg b) f (d m) s).input = point a (neg b) f (d m) s := rfl
      simp [grade,win,propose,evidence,e,judge,atPoint,eq,validAnswer]
      split <;> simp_all
  · simp [grade,win,propose,atPoint,validAnswer]

def attempts (m : Request) (k : Nat → Option Signature → Program) : Nat → Nat → Program
  | 0, used => k used none
  | n+1, used => .trial m fun
    | none => attempts m k n (used+1)
    | some o => k (used+1) (some o)

theorem checkAttempts (a : Matrix) (b : Relation) (f : Expand) (base : Oracle)
    (m : Request) (k : Nat → Option Signature → Program) (n used : Nat) :
    check a b f base (attempts m k n used) =
    retriesFor m (fun i o => check a b f base (k i o)) n used := by
  induction n generalizing used with
  | zero => rfl
  | succ n ih =>
    rw [attempts,check,retriesFor]
    apply congrArg (Play.sign m)
    funext o
    cases o with
    | none => exact ih _
    | some => rfl

def terminal (a : Matrix) (b : Relation) (f : Expand) (d : DigestFn) (past : List Frame)
    (out : Submission) : Option Frame → Program
  | none => .halt
  | some m => .last (point a (neg b) f (d m) out.2) (propose a b f d past m out.2)

def program (a : Matrix) (b : Relation) (f : Expand) (d : DigestFn) :
    List Frame → Search → Program
  | _, .stop => .halt
  | past, .submit out => terminal a b f d past out (decode out.1 out.2.2.1)
  | past, .query x k => .ask x fun v => program a b f d past (k v)
  | past, .sign m k => attempts (request d m)
      (fun i o => program a b f d (m::past) (k i o)) 512 0

attribute [local irreducible] decode

theorem checkProgram (a : Matrix) (b : Relation) (f : Expand) (d : DigestFn) (base : Oracle)
    (past : List Frame) (p : Search) :
    check a b f base (program a b f d past p) =
      expand 512 (client a (neg b) f d (.target b base) past p) := by
  induction p generalizing past with
  | stop => rfl
  | submit out =>
    rw [program,client]
    cases decode out.1 out.2.2.1 with
    | none => rfl
    | some m => simp only [terminal,finish,check,expand,proposeEq]
  | query x k ih => simp only [program,client,check,expand,ih]
  | sign m k ih => simp only [program,client,checkAttempts,expand,ih]

#print axioms checkProgram

end
end LatticePost.Fork
