import Freeze

/-! Restore the distribution over all signing tapes, including unused
    draws after early termination, and relate it to the Section 7 score. -/
namespace LatticePost.Fork
open ClassicalGame PointMass ClassicalStep
open Classical
noncomputable section
open Transform Bounds Forgery
set_option exponentiation.threshold 30000

theorem sumFlat {A B : Type} (xs : List A) (ys : A → List B) (f : B → Nat) :
    total (xs.flatMap ys) f = total xs (fun x => total (ys x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,sumAppend,ih,total]

def rolls (ds : List Draws) (vs : List Seeds) : Nat → List Coins
  | 0 => [[]]
  | t+1 => ds.flatMap fun u => vs.flatMap fun v =>
    (rolls ds vs t).map fun cs => (u,v)::cs

theorem rollSize (ds : List Draws) (vs : List Seeds) (t : Nat) :
    (rolls ds vs t).length = ways ds vs t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [rolls,List.length_flatMap,List.length_map,ih,List.map_const',
      List.sum_replicate_nat,more]

def flag (a : Matrix) (b : Relation) (f : Expand) (h : Oracle) (o : Option Answer) :=
  bit ((validAnswer a b f h o).isSome = true)

theorem observe (a : Matrix) (b : Relation) (f : Expand) (h : Oracle) (p : Reader) :
    won (tag a b f p) h = flag a b f h (run h p) := by
  simp only [won,tag,Option.isSome_map,result,flag]

theorem frozenScore (a : Matrix) (b : Relation) (f : Expand) (h : Oracle)
    (ds : List Draws) (vs : List Seeds) (step : Attempt) (ind : Independent step)
    (p : Program) (w : View) (localW : LocalView w) (q t : Nat)
    (fit : Fits (check a b f h p) q t) :
    score ds vs step (check a b f h p) t (w h) =
      total (rolls ds vs t) (fun cs => won (tag a b f (freeze step p cs w)) h) := by
  induction p generalizing w q t with
  | halt =>
    simp only [check,score,observe,freeze,run,flag,validAnswer,Option.isSome_none,bit,
      Bool.false_eq_true,if_false,constant,Nat.mul_zero]
  | last x k =>
    have eq : reply w x (h x) = w h x := localW _ _ _ rfl
    simp only [check,score,observe,freeze,run,eq,flag,constant,rollSize,bit]
    split <;> simp
  | ask x k ih =>
    rw [check,Fits] at fit
    have eq : reply w x (h x) = w h x := localW _ _ _ rfl
    rw [check,score,ih _ w localW _ _ (fit.2 _)]
    simp only [observe,freeze,run,eq]
  | trial m k ih =>
    rw [check,Fits] at fit
    cases t with
    | zero => exact False.elim (Nat.lt_irrefl _ fit.1)
    | succ t =>
      rw [check,score,rolls,sumFlat]
      apply eqSum
      intro u
      rw [sumFlat]
      apply eqSum
      intro v
      rw [sumMap]
      simp only [freeze,Nat.add_sub_cancel]
      rw [(ind m u v (w h) dummy).1]
      exact ih _ (update step m u v w) (updateLocal step ind _ _ _ _ localW) _ _ (fit.2 _)

#print axioms rollSize
#print axioms frozenScore

variable {qH qS : Nat}

def fixedProgram (g : Game qH qS) (a : Matrix) (b : Relation) :=
  program a b g.challenge (g.digest a (neg b)) [] (g.strategy a (neg b))

theorem fitProgram (g : Game qH qS) (a : Matrix) (b : Relation) (h : Oracle) :
    Fits (check a b g.challenge h (fixedProgram g a b)) (qH+1) (512*qS) := by
  rw [fixedProgram,checkProgram]
  exact fitsExpand 512 _ _ _ (budgetClient _ _ _ _ _ _ _ _ _ (g.budget _ _))

def fixedReader (g : Game qH qS) (a : Matrix) (b : Relation) (cs : Coins) : Reader :=
  freeze (simulate a (Recovery.full (neg b)) g.challenge) (fixedProgram g a b) cs id

theorem scoreBridge (g : Game qH qS) (a : Matrix) (b : Relation) (h : Oracle) :
    score draws.xs seeds.xs (simulate a (Recovery.full (neg b)) g.challenge)
      (expand 512 (play g a (neg b) (.target b h))) (512*qS) h =
    total (rolls draws.xs seeds.xs (512*qS)) (fun cs =>
      won (tag a b g.challenge (fixedReader g a b cs)) h) := by
  have e := frozenScore a b g.challenge h draws.xs seeds.xs _ (independentSim a b g.challenge)
    (fixedProgram g a b) id (fun _ _ _ h => h) _ _ (fitProgram g a b h)
  rw [fixedProgram,checkProgram] at e
  exact e

def tapesFor (s : Nat) := rolls draws.xs seeds.xs (512*s)

theorem bridge (g : Game qH qS) (a : Matrix) (b : Relation) :
    experiment g a (neg b) (.target b) = total (tapesFor qS)
      (fun cs => wins a b g.challenge (fixedReader g a b cs)) := by
  unfold experiment wins
  rw [commute (tapesFor qS) tables.xs]
  exact eqSum _ (scoreBridge g a b)

theorem fixedBound (g : Game qH qS) (a : Matrix) (b : Relation) (cs : Coins) :
    (wins a b g.challenge (fixedReader g a b cs))^2 * (256^48)^2 ≤
      (qH+1) * (forks a b g.challenge (fixedReader g a b cs) * (256^48)^2 +
        (qH+1)*tableCount^2*collisions g.challenge) :=
  fixedFork a b _ _ _ (readBound a b _ _ _ _ id _ _ (fitProgram g a b dummy)) (covered _ _ _ _)

#print axioms bridge
#print axioms fixedBound

end
end LatticePost.Fork
