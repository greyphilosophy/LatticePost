import GateCounts

/-! A stopping test for a single job on a shared challenge table.
    One read is exact. In the independent-seed experiment the winning
    count is the usual capped geometric count. -/
namespace LatticePost.Completion.Job
open PointMass
open ClassicalGame (Play Rules Table Fits score real ways exchangeCount weighted scaleL)
variable {X V D M O K : Type} {n m : Nat}

def stopOnRelease (msg : M) : Nat → Play X V M O
  | 0 => .stop false
  | t+1 => .sign msg (fun o => if o.isSome then .stop true else stopOnRelease msg t)

theorem fit (msg : M) (t : Nat) :
    Fits (stopOnRelease (X := X) (V := V) (O := O) msg t) 0 t := by
  induction t with
  | zero => simp [stopOnRelease,Fits]
  | succ t ih =>
    rw [stopOnRelease,Fits]
    refine ⟨by omega,?_⟩
    intro o
    split
    · trivial
    · exact ih

def events (ds : List D) (vs : List V) (r : Rules X V D M O) (msg : M) :=
  total ds (fun d => total vs (fun v => bit ((r.check msg d v).isSome = true)))

theorem branches (xs : List D) (p : D → Bool) (a b : Nat) :
    total xs (fun x => if p x then a else b) + total xs (fun x => bit (p x = true))*b =
      total xs (fun x => bit (p x = true))*a + xs.length*b := by
  rw [scale,scale,← constant,← plus,← plus]
  apply congrArg (total xs)
  funext x
  cases p x <;> simp [bit]

theorem twoBranches (ds : List D) (vs : List V) (r : Rules X V D M O) (msg : M) (a b : Nat) :
    total ds (fun d => total vs (fun v => if (r.check msg d v).isSome then a else b)) +
      events ds vs r msg*b = events ds vs r msg*a + ds.length*vs.length*b := by
  rw [events,scale,scale,Nat.mul_assoc ds.length,← constant ds,← plus,← plus]
  exact congrArg (total ds) (funext fun d => branches vs (fun v => (r.check msg d v).isSome) a b)

theorem eventCap (ds : List D) (vs : List V) (r : Rules X V D M O) (msg : M) :
    events ds vs r msg ≤ ds.length*vs.length := by
  rw [events,← constant]
  apply monotone
  intro d
  rw [← Nat.mul_one vs.length,← constant]
  apply monotone
  intro v; unfold bit; split <;> decide

variable [DecidableEq X]

theorem freshScore (ds : List D) (vs : List V) (r : Rules X V D M O) (msg : M)
    (t : Nat) (h : Table X V) :
    score ds vs (ClassicalGame.fresh r) (stopOnRelease msg t) t h =
      wins (ds.length*vs.length) (events ds vs r msg)
        (ds.length*vs.length-events ds vs r msg) t := by
  induction t generalizing h with
  | zero => simp [stopOnRelease,score,wins]
  | succ t ih =>
    let C := ds.length*vs.length
    let s := events ds vs r msg
    let B := wins C s (C-s) t
    have e (d v) :
        let a := ClassicalGame.fresh r msg d v h
        score ds vs (ClassicalGame.fresh r) (if a.1.isSome then .stop true else stopOnRelease msg t)
          (t+1-1) a.2 = if (r.check msg d v).isSome then C^t else B := by
      dsimp only [ClassicalGame.fresh,ClassicalGame.send,Nat.add_sub_cancel]
      split
      · rw [score]; rfl
      · exact ih _
    rw [stopOnRelease,score,wins]
    simp only [e]
    have le := eventCap ds vs r msg
    have eq := twoBranches ds vs r msg (C^t) B
    change _ = s*C^t + (C-s)*B
    apply Nat.add_right_cancel (m := s*B)
    rw [Nat.add_assoc (s*C^t),← Nat.add_mul,Nat.sub_add_cancel le]
    exact eq

def count (ds : List D) (vs : List V) (hs : List (Table X V)) (r : Rules X V D M O)
    (msg : M) (t : Nat) :=
  total hs (score ds vs (real r) (stopOnRelease msg t) t)

theorem firstExact (ds : List D) (vs : Space V m) (hs : Space (Table X V) n)
    (r : Rules X V D M O) (msg : M) :
    count ds vs.xs hs.xs r msg 1 = n*events ds vs.xs r msg := by
  have each (h) : score ds vs.xs (real r) (stopOnRelease msg 1) 1 h =
      total ds (fun d => total vs.xs (fun _ =>
        bit ((r.check msg d (h (r.point msg d))).isSome = true))) := by
    rw [stopOnRelease,score]
    apply congrArg (total ds)
    funext d
    apply congrArg (total vs.xs)
    funext v
    dsimp only [real]
    split <;> simp_all [score,ways,stopOnRelease,bit]
  rw [count,events,scaleL]
  rw [funext each]
  rw [commute hs.xs ds]
  apply congrArg (total ds)
  funext d
  have e := exchangeCount hs vs [] (fun _ => 1) (by intro _ _ _; rfl)
    (r.point msg d) (by simp) (fun v _ => bit ((r.check msg d v).isSome = true))
  simpa only [ClassicalGame.weighted,Nat.one_mul,constant,hs.size] using e

#print axioms fit
#print axioms freshScore
#print axioms firstExact
end LatticePost.Completion.Job
