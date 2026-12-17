import WideReduction
import Theorem3

/-!
Fresh frames in the mixed-width game. A submission supplies the decoded
symbol frame explicitly. The game checks membership in its response box
and uses the ordinary verification query. Every attempted frame is logged.
-/
namespace LatticePost.Wide.ForgeryGame
open PointMass ClassicalGame Bounds
open Classical
noncomputable section
set_option exponentiation.threshold 30000

structure Frame where
  idx : Wide.Index
  word : Fin 1280 → Fin (2 * halfRadix idx)

def lo (m : Frame) : Vec 1280 := fun i =>
  let j := ((m.word i).val : Int) - halfRadix m.idx
  j * (width m.idx : Int) + if j ≥ 0 then 1 else 0

abbrev DigestFn := Frame → Digest
def request (d : DigestFn) (m : Frame) : Msg := ⟨m.idx,lo m,d m⟩

inductive Search where
  | stop
  | submit (m : Frame) (s : Signature)
  | query (x : Input) (next : Seeds → Search)
  | attempt (m : Frame) (next : Option Signature → Search)

def Win (past : List Frame) (m : Frame) (s : Signature) (v : Seeds) : Prop :=
  m ∉ past ∧ inBox (width m.idx) (lo m) s.2.1 ∧ Forgery.ResponseBound s.2.1 ∧
    (digits 1536).xs.countP s.2.2 ≤ 55 ∧ s.1 = v

def matchDigest (d : DigestFn) (past : List Frame) (m : Frame) :=
  past.find? (fun old => decide (d old = d m))

/-- The collision solver can output the first matching previous frame and
    the submission. Only the target judge sees the unmodified oracle. -/
def grade (a : Matrix) (t : Relation) (f : Expand) (d : DigestFn)
    (past : List Frame) (m : Frame) (s : Signature) (v : Seeds) (e : Forgery.Event) : Bool :=
  if Win past m s v then
    match e, matchDigest d past m with
    | .forgery, _ => true
    | .collision, some old => decide (old ≠ m ∧ d old = d m)
    | .target b base, none => decide (Forgery.Target a b f base (Forgery.answer a t f (d m) s))
    | _, _ => false
  else false

def play (a : Matrix) (t : Relation) (f : Expand) (d : DigestFn) (e : Forgery.Event) :
    List Frame → Search → Wide.Test
  | _, .stop => .stop false
  | past, .submit m s => .ask (Forgery.point a t f (d m) s) fun v =>
      .stop (grade a t f d past m s v e)
  | past, .query x k => .ask x (fun v => play a t f d e past (k v))
  | past, .attempt m k => .sign (request d m) (fun v => play a t f d e (m::past) (k v))

structure Game (q n : Nat) where
  challenge : Expand
  digest : Matrix → Relation → DigestFn
  strategy : Matrix → Relation → Search
  budget : ∀ a t, Fits (play a t challenge (digest a t) .forgery [] (strategy a t)) q n

def model (q n : Nat) : Model (Game q n) q n where
  challenge := Game.challenge
  test g a t := play a t g.challenge (g.digest a t) .forgery [] (g.strategy a t)
  budget g := g.budget

def Safe (d : DigestFn) (past : List Frame) (base h : Oracle) : Prop :=
  ∀ x : Input, (∀ m ∈ past, d m ≠ x.1) → h x = base x

theorem preserve (a : Matrix) (t : Full) (f : Expand) (d : DigestFn)
    (past : List Frame) (m : Frame) (base h : Oracle) (safe : Safe d past base h)
    (u : Bundle) (v : Seeds) :
    Safe d (m::past) base (Wide.simulated a t f (request d m) u v h).2 := by
  intro x outside
  have same := safe x (fun old mem => outside old (List.mem_cons_of_mem _ mem))
  rw [← same]
  unfold Wide.simulated simulator
  split
  · exact Forgery.postOutside _ _ _ _ _ _ _ _ (outside m (by simp))
  · rfl

private theorem finishSplit (a : Matrix) (b : Relation) (f : Expand) (d : DigestFn)
    (past : List Frame) (m : Frame) (s : Signature) (base h : Oracle)
    (safe : Safe d past base h) (n : Nat) :
    let v := h (Forgery.point a (Forgery.neg b) f (d m) s)
    let run := fun e => Forgery.payout (grade a (Forgery.neg b) f d past m s v e) n
    run .forgery = run .collision + run (.target b base) := by
  dsimp only
  by_cases win : Win past m s (h (Forgery.point a (Forgery.neg b) f (d m) s))
  · simp only [grade,if_pos win]
    cases e : matchDigest d past m with
    | some old =>
      have mem := List.mem_of_find?_eq_some e
      have found := List.find?_some e
      have ok : old ≠ m ∧ d old = d m :=
        ⟨fun he => win.1 (he ▸ mem),of_decide_eq_true found⟩
      simp [Forgery.payout,ok.1,ok.2]
    | none =>
      have outside : ∀ old ∈ past, d old ≠ d m := by
        intro old mem eq
        exact List.find?_eq_none.mp e old mem (decide_eq_true eq)
      have ok := Forgery.targetOfCheck a b f (d m) s base win.2.2.1
        (win.2.2.2.2.trans (safe _ outside))
      simp [Forgery.payout,ok]
  · simp [grade,win,Forgery.payout]

theorem partition (a : Matrix) (b : Relation) (f : Expand) (d : DigestFn)
    (past : List Frame) (p : Search) (base h : Oracle) (safe : Safe d past base h)
    (ds : List Bundle) (vs : List Seeds) (n : Nat) :
    let run := fun e => score ds vs (Wide.simulated a (Recovery.full (Forgery.neg b)) f)
      (play a (Forgery.neg b) f d e past p) n h
    run .forgery = run .collision + run (.target b base) := by
  induction p generalizing past n h with
  | stop => simp only [play,score,Bool.false_eq_true,if_false,Nat.add_zero]
  | submit m s =>
    simp only [play,score]
    exact finishSplit a b f d past m s base h safe (ways ds vs n)
  | query x k ih =>
    simp only [play,score]
    exact ih (h x) past h safe n
  | attempt m k ih =>
    simp only [play,score]
    rw [← plus]
    apply congrArg (total ds)
    funext u
    rw [← plus]
    apply congrArg (total vs)
    funext v
    exact ih _ _ _ (preserve a _ f d past m base h safe u v) _

variable {q n : Nat}

def countEvent (g : Game q n) (ev : Relation → Oracle → Forgery.Event) :=
  total Forgery.blocks.xs fun ab =>
    let t := Forgery.neg ab.2
    total tables.xs fun base =>
      score bundles.xs seeds.xs (Wide.simulated ab.1 (Recovery.full t) g.challenge)
        (play ab.1 t g.challenge (g.digest ab.1 t) (ev ab.2 base) [] (g.strategy ab.1 t)) n base

def collisions (g : Game q n) := countEvent g (fun _ _ => .collision)
def targets (g : Game q n) := countEvent g .target

theorem splitCount (g : Game q n) : (model q n).uniform g = collisions g + targets g := by
  have swap : total Forgery.blocks.xs
      (fun ab => (model q n).decision g ab.1 (Forgery.neg ab.2)) = (model q n).uniform g := by
    unfold Forgery.blocks Model.uniform
    rw [prodSum]
    apply congrArg (total setups.xs)
    funext a
    exact reindex (tuples 1536 8380417) Forgery.neg Forgery.neg Forgery.negNeg Forgery.negNeg
      ((model q n).decision g a)
  rw [← swap,collisions,targets,countEvent,countEvent,← plus]
  apply congrArg (total Forgery.blocks.xs)
  funext ab
  dsimp only
  rw [← plus]
  apply congrArg (total tables.xs)
  funext base
  exact partition ab.1 ab.2 g.challenge (g.digest ab.1 (Forgery.neg ab.2)) []
    (g.strategy ab.1 (Forgery.neg ab.2)) base base (fun _ _ => rfl) bundles.xs seeds.xs n

/-- Fresh-frame success is bounded by simulation error, the public
    decision advantage and the two independent uniform-game scores. -/
theorem forgery (gs : List (Game q n)) :
    total gs (model q n).realCount * 8380417^1536 * 2^2301 ≤
      ((model q n).advantage gs + (total gs collisions + total gs targets) * 9^2816) * 2^2301 +
      Model.trials n gs * 8380417^1536 * charge q n := by
  apply (model q n).transfer
  rw [← plus]
  exact Nat.le_of_eq (congrArg (total gs) (funext splitCount))

#print axioms preserve
#print axioms partition
#print axioms splitCount
#print axioms forgery
end
end LatticePost.Wide.ForgeryGame
