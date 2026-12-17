import Classical

/-!
Section 8. A fixed classical strategy with its auxiliary and signing coins
fixed is an adaptive read tree. Expose the first visit to a point, not
necessarily the final verification read. Replay from that visit using an
independent uniform table on all coordinates absent from its prefix.
-/
namespace LatticePost.Fork
open ClassicalGame PointMass ClassicalStep
open Classical
noncomputable section

inductive Tree (X V Y : Type) where
  | stop (out : Y)
  | ask (x : X) (k : V → Tree X V Y)

variable {X V Y : Type} {n m : Nat}

def run (h : Table X V) : Tree X V Y → Y
  | .stop y => y
  | .ask x k => run h (k (h x))

def reads (h : Table X V) : Tree X V Y → List X
  | .stop _ => []
  | .ask x k => x :: reads h (k (h x))

/-- The only information retained by a replay is the replies to the
    strict prefix. At the first visit itself use a new reply. -/
def prior (h : Table X V) (x : X) : Tree X V Y → List X
  | .stop _ => []
  | .ask y k => if y = x then [] else y :: prior h x (k (h y))

theorem omitted (h : Table X V) (x : X) (p : Tree X V Y) : x ∉ prior h x p := by
  induction p with
  | stop => simp [prior]
  | ask y k ih =>
    rw [prior]
    split
    · simp
    · rename_i ne
      simp [Ne.symm ne,ih]

theorem stable (p : Tree X V Y) (h g : Table X V) (x : X)
    (agree : ∀ y ∈ prior h x p, h y = g y) :
    prior g x p = prior h x p ∧ (x ∈ reads g p ↔ x ∈ reads h p) := by
  induction p with
  | stop => simp [prior,reads]
  | ask y k ih =>
    by_cases e : y = x
    · simp [prior,reads,e]
    rw [prior,if_neg e] at agree
    have same := agree y List.mem_cons_self
    obtain ⟨a,b⟩ := ih (h y) (fun z hz => agree z (List.mem_cons_of_mem _ hz))
    simp only [prior,if_neg e,reads,← same,a,List.mem_cons,b,true_and]

def paste (pre : List X) (h g : Table X V) : Table X V :=
  fun y => if y ∈ pre then h y else g y

def replay (p : Tree X V Y) (x : X) (h g : Table X V) : Table X V :=
  paste (prior h x p) h g

theorem samePrefix (p : Tree X V Y) (x : X) (h g : Table X V) :
    prior (replay p x h g) x p = prior h x p ∧
      (x ∈ reads (replay p x h g) p ↔ x ∈ reads h p) :=
  stable p h _ x (by intro y hy; simp [replay,paste,hy])

theorem newReply (p : Tree X V Y) (x : X) (h g : Table X V) :
    replay p x h g x = g x := by simp [replay,paste,omitted]

/-- Exchange the two suffixes using the first run's prefix. -/
def swap (p : Tree X V Y) (x : X) (a : Table X V × Table X V) :=
  (replay p x a.1 a.2,paste (prior a.1 x p) a.2 a.1)

theorem swapTwice (p : Tree X V Y) (x : X) (a : Table X V × Table X V) :
    swap p x (swap p x a) = a := by
  rcases a with ⟨h,g⟩
  simp only [swap]
  apply Prod.ext <;> funext y <;> simp only [replay,paste]
  all_goals
    have e := (samePrefix p x h g).1
    unfold replay at e
    rw [e]
    split <;> rfl

theorem replayAgain (p : Tree X V Y) (x : X) (h g k : Table X V) :
    replay p x (replay p x h g) k = replay p x h k := by
  change paste (prior (replay p x h g) x p) (replay p x h g) k = _
  rw [(samePrefix p x h g).1]
  funext y
  simp only [replay,paste]
  split <;> rfl

#print axioms samePrefix
#print axioms newReply
#print axioms swapTwice

end
end LatticePost.Fork
