import FinalRead

/-! Compile the adaptive strategy against a fixed signing tape, preserving
    retries, exhaustion, programmed replies and unused signing draws. -/
namespace LatticePost.Direct
open Classical PointMass ClassicalGame Transform Bounds Forgery Fork Fork.Ideal
noncomputable section
set_option exponentiation.threshold 30000

variable {q s f : Nat}

def step (a : Matrix) (b : Relation) (g : Map49) :=
  simulate a (Recovery.full (neg b)) (expansion g)

def single (a : Matrix) (b : Relation) (y : Output) :=
  simulate a (Recovery.full (neg b)) (fun _ => encodeWord y)

theorem oneExpansion (a : Matrix) (b : Relation) (g : Map49) (m : Request)
    (u : Draws) (v : Seeds) :
    single a b (g v) m u v = step a b g m u v := by
  unfold single step simulate
  simp only [simulator,tape,post,expansion]

/-- On early success fill unused slots by rereading the same seed.
    These cache hits never consume another signing tape entry. -/
def pad (v : Seeds) (p : Plan q f) : (n : Nat) → Plan q (f+n)
  | 0 => p
  | n+1 => .expand v fun _ => pad v p n

theorem padEq (a : Matrix) (b : Relation) (g : Map49) (h : Oracle) (u : Input → Bool)
    (v : Seeds) (p : Plan q f) (n : Nat) :
    score a b g h u (pad v p n) = score a b g h u p := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

abbrev Continue (q f : Nat) := Nat → Option Signature → Coins → View → Plan q f

def trials (a : Matrix) (b : Relation) (m : Request) (k : Continue q f) :
    (n : Nat) → Nat → Coins → View → Plan q (f+n)
  | 0, used, cs, w => k used none cs w
  | _+1, _, [], _ => .stop none
  | n+1, used, (u,v)::cs, w => .expand v fun y =>
    let act := single a b y
    let w' := update act m u v w
    match (act m u v dummy).1 with
    | none => trials a b m k n (used+1) cs w'
    | some sig => pad v (k (used+1) (some sig) cs w') n

def observed (a : Matrix) (b : Relation) (g : Map49) (h : Oracle)
    (p : Program) (cs : Coins) (w : View) :=
  flag a b (expansion g) h (run h (freeze (step a b g) p cs w))

theorem trialsEq (a : Matrix) (b : Relation) (g : Map49) (h : Oracle) (m : Request)
    (k : Continue q f) (j : Nat → Option Signature → Program)
    (same : ∀ i o cs w u, score a b g h u (k i o cs w) = observed a b g h (j i o) cs w)
    (n used : Nat) (cs : Coins) (w : View) (u : Input → Bool) :
    score a b g h u (trials a b m k n used cs w) =
      observed a b g h (attempts m j n used) cs w := by
  induction n generalizing used cs w with
  | zero => exact same _ _ _ _ _
  | succ n ih =>
    cases cs with
    | nil =>
      simp [trials,score,Bridge.project,Bridge.eval,observed,attempts,freeze,run,flag,validAnswer,bit]
    | cons pair cs =>
      rcases pair with ⟨r,v⟩
      have up : update (single a b (g v)) m r v w = update (step a b g) m r v w := by
        unfold update
        rw [oneExpansion]
      rw [trials,attempts]
      simp only [score,Bridge.project,Bridge.eval,observed,freeze,up,oneExpansion]
      cases e : (step a b g m r v dummy).1 with
      | none => exact ih _ _ _
      | some sig =>
        exact (padEq a b g h u v (k (used+1) (some sig) cs _) n).trans
          (same _ _ _ _ _)

def compile (a : Matrix) (b : Relation) (d : DigestFn) {q s f : Nat}
    (p : Strategy q s f) (past : List Frame) (cs : Coins) (w : View) : Plan (q+1) f :=
  match p with
  | .stop => .stop none
  | .submit out => finalPlan a b d past out w (decode out.1 out.2.2.1)
  | .query x k => .read x fun v => compile a b d (k (reply w x v)) past cs w
  | .expand v k => .expand v fun y => compile a b d (k y) past cs w
  | .sign m k => trials a b (request d m)
      (fun i o => compile a b d (k i o) (m::past)) 512 0 cs w

theorem compileEq (a : Matrix) (b : Relation) (g : Map49) (h : Oracle) (d : DigestFn)
    (p : Strategy q s f) (past : List Frame) (cs : Coins) (w : View) (u : Input → Bool) :
    score a b g h u (compile a b d p past cs w) =
      observed a b g h (program a b (expansion g) d past (erase g p)) cs w := by
  induction p generalizing past cs w u with
  | stop =>
    simp [score,compile,Bridge.project,Bridge.eval,observed,erase,program,freeze,run,flag,validAnswer,bit]
  | submit out => exact finalEq _ _ _ _ _ _ _ _ _ _ _
  | query x k ih =>
    rw [compile,erase,program]
    exact ih (reply w x (h x)) past cs w (Bridge.mark u x)
  | expand v k ih => exact ih (g v) past cs w u
  | sign m k ih =>
    rw [compile,erase,program]
    exact trialsEq _ _ _ _ _ _ _ (fun i o => ih i o (m::past)) _ _ _ _ _

def solver (r : Restricted q s f) (a : Matrix) (b : Relation) (cs : Coins) : Plan (q+1) f :=
  compile a b (r.digest a (neg b)) (r.strategy a (neg b)) [] cs id

/-- Equality before averaging or applying any probability bound. -/
theorem solverEq (r : Restricted q s f) (a : Matrix) (b : Relation) (cs : Coins)
    (g : Map49) (h : Oracle) :
    score a b g h (fun _ => false) (solver r a b cs) =
      won (tag a b (game r g).challenge (fixedReader (game r g) a b cs)) h := by
  rw [observe,solver,compileEq]
  rfl

#print axioms oneExpansion
#print axioms padEq
#print axioms trialsEq
#print axioms compileEq
#print axioms solverEq

end
end LatticePost.Direct
