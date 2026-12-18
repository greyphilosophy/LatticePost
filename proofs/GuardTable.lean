import GuardMass
import SharedJob

/-! Exact first-read averaging and a finite-buffer transfer.
    The table remains fixed over all trials in a job. -/
namespace LatticePost.Completion.Guard
open PointMass Reference.Signer
open ClassicalGame (Table Rules scaleL)
variable {X V A M O Y H : Type} {n m D G : Nat}

def success (f : Y → Event O) (y : Y) := award released (f y)

theorem schedule (hs : List H) (ys : List Y) (pad : Y) (f : H → Y → Event O)
    (gate : G ≤ D) (bound : D * total hs (fun h => total ys (success (f h))) ≤
      hs.length*ys.length*G) (t : Nat) :
    D^t * total hs (fun h => score ys pad released (f h) t) ≤
      hs.length*ys.length^t * wins D G (D-G) t := by
  have part (h) : total ys (success (f h)) + total ys (fun y => retry (f h y)) ≤
      ys.length := by
    rw [← plus,← Nat.mul_one ys.length,← constant]
    apply monotone
    intro y
    unfold success
    cases f h y with
    | none => exact Nat.zero_le _
    | some z => cases z <;> exact Nat.le_refl _
  simp only [scoreEq,released,Nat.mul_zero,Nat.add_zero]
  exact cap hs _ _ _ _ _ part gate bound t

def hit (r : Rules X V A M O) (msg : M) (h : Table X V) (a : A) :=
  bit ((r.check msg a (h (r.point msg a))).isSome = true)

theorem first [DecidableEq X] (ds : List A) (vs : Space V m) (hs : Space (Table X V) n)
    (r : Rules X V A M O) (msg : M) :
    total hs.xs (fun h => total ds (hit r msg h)) * vs.xs.length =
      hs.xs.length * Job.events ds vs.xs r msg := by
  rw [Job.events,scaleL,PointMass.commute hs.xs ds,scale]
  apply congrArg (total ds)
  funext d
  have e := ClassicalGame.exchangeCount hs vs [] (fun _ => 1) (by intro _ _ _; rfl)
    (r.point msg d) (by simp) (fun v _ => bit ((r.check msg d v).isSome = true))
  simpa only [ClassicalGame.weighted,Nat.one_mul,constant,← scaleL,hit,
    Nat.mul_comm vs.xs.length,← scale] using e

theorem under [DecidableEq X] (ds : List A) (vs : Space V m) (hs : Space (Table X V) n)
    (r : Rules X V A M O) (msg : M) (ys : List Y) (f : Table X V → Y → Event O)
    (pos : 0 < ds.length * vs.xs.length)
    (rate : D * Job.events ds vs.xs r msg ≤ ds.length*vs.xs.length*G)
    (one : ∀ h, total ys (success (f h)) * ds.length ≤ ys.length * total ds (hit r msg h)) :
    D * total hs.xs (fun h => total ys (success (f h))) ≤ hs.xs.length*ys.length*G := by
  have h := monotone hs.xs one
  rw [← scale,← scaleL] at h
  have b := Nat.mul_le_mul_right vs.xs.length h
  rw [Nat.mul_assoc ys.length,first] at b
  apply Nat.le_of_mul_le_mul_right _ pos
  refine Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul_left D b) ?_)
  have u := Nat.mul_le_mul_left (hs.xs.length*ys.length) rate
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans u (Nat.le_of_eq (by ac_rfl)))

#print axioms schedule
#print axioms first
#print axioms under
end LatticePost.Completion.Guard
