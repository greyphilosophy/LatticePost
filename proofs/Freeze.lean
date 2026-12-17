import Program

/-!
Freeze the simulator tapes. A programmed read at x may ignore the
underlying reply at x. Counting that read still costs at most one query.
A simulated signing attempt has no base-table reads.
-/
namespace LatticePost.Fork
open ClassicalGame PointMass ClassicalStep
open Classical
noncomputable section
open Transform Bounds Forgery
set_option exponentiation.threshold 30000

abbrev Coins := List (Draws × Seeds)
abbrev View := Oracle → Oracle

def LocalView (w : View) : Prop := ∀ h g x, h x = g x → w h x = w g x

def Independent (step : Attempt) : Prop := ∀ m u v h g,
    (step m u v h).1 = (step m u v g).1 ∧
      ∀ x, h x = g x → (step m u v h).2 x = (step m u v g).2 x

theorem independentSim (a : Matrix) (b : Relation) (f : Expand) :
    Independent (simulate a (Recovery.full (neg b)) f) := by
  have aux (v : Seeds) (h g : Oracle) (o : Option (Input × Signature)) :
      (commit v h o).1 = (commit v g o).1 ∧
        ∀ x, h x = g x → (commit v h o).2 x = (commit v g o).2 x := by
    cases o with
    | none => exact ⟨rfl,fun _ e => e⟩
    | some pair =>
      rcases pair with ⟨y,s⟩
      refine ⟨rfl,?_⟩
      intro x e
      simp only [commit,put,e]
  intro m u v h g
  exact aux v h g _

def update (step : Attempt) (m : Request) (u : Draws) (v : Seeds) (w : View) : View :=
  fun h => (step m u v (w h)).2

theorem updateLocal (step : Attempt) (ind : Independent step) (m : Request)
    (u : Draws) (v : Seeds) (w : View) (localW : LocalView w) :
    LocalView (update step m u v w) :=
  fun h g x e => (ind m u v _ _).2 x (localW h g x e)

def dummy : Oracle := fun _ _ => 0
def reply (w : View) (x : Input) (v : Seeds) := w (fun _ => v) x

def freeze (step : Attempt) : Program → Coins → View → Reader
  | .halt, _, _ => .stop none
  | .last x k, _, w => .ask x fun v => .stop (atPoint x (k (reply w x v)))
  | .ask x k, cs, w => .ask x fun v => freeze step (k (reply w x v)) cs w
  | .trial _ _, [], _ => .stop none
  | .trial m k, (u,v)::cs, w =>
    freeze step (k (step m u v dummy).1) cs (update step m u v w)

theorem covered (step : Attempt) (p : Program) (cs : Coins) (w : View) :
    Covers (freeze step p cs w) := by
  induction p generalizing cs w with
  | halt => intro h s e; contradiction
  | last x k =>
    intro h s e
    rw [freeze,run,run] at e
    simp only [freeze,reads,atPointEq _ _ _ e,List.mem_cons,true_or]
  | ask x k ih =>
    intro h s e
    rw [freeze,run] at e
    rw [freeze,reads]
    exact List.mem_cons_of_mem _ (ih _ cs w h s e)
  | trial m k ih =>
    cases cs with
    | nil => intro h s e; contradiction
    | cons pair cs =>
      rcases pair with ⟨u,v⟩
      rw [freeze]
      exact ih _ _ _

theorem readBound (a : Matrix) (b : Relation) (f : Expand) (step : Attempt)
    (p : Program) (cs : Coins) (w : View) (q t : Nat)
    (fit : Fits (check a b f dummy p) q t) (h : Oracle) :
    (reads h (freeze step p cs w)).length ≤ q := by
  induction p generalizing cs w q t with
  | halt => exact Nat.zero_le _
  | last x k =>
    rw [check,Fits] at fit
    simp only [freeze,reads,List.length_cons,List.length_nil]
    exact fit.1
  | ask x k ih =>
    rw [check,Fits] at fit
    rw [freeze,reads,List.length_cons]
    have := ih (reply w x (h x)) cs w _ _ (fit.2 _)
    omega
  | trial m k ih =>
    rw [check,Fits] at fit
    cases cs with
    | nil => exact Nat.zero_le _
    | cons pair cs =>
      rcases pair with ⟨u,v⟩
      rw [freeze]
      exact ih _ _ _ _ _ (fit.2 _)

#print axioms independentSim
#print axioms covered
#print axioms readBound

end
end LatticePost.Fork
