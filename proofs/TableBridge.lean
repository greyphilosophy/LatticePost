import SeedBridge
import Moments

/-! Independent full tables and the lazy client of SeedBridge have the
    same real score. No independence of the client's successive queries
    is assumed. The terminal challenge must have been read. -/
namespace LatticePost.Bridge
open Classical PointMass ClassicalGame Fork
noncomputable section

variable {X S Y : Type} {q f m d n l : Nat}

def cover (a : X → Option S) (h : X → S) (x : X) := (a x).getD (h x)
def save (a : X → Option S) (x : X) (s : S) :=
  fun z => if z = x then some ((a x).getD s) else a z

theorem refresh (hs : Space (X → S) n) (ss : Space S m) (a : X → Option S)
    (x : X) (test : S → (X → S) → Nat) :
    total ss.xs (fun s => total hs.xs (fun h => test ((a x).getD s) (cover (save a x s) h))) =
      total hs.xs (fun h => test (cover a h x) (cover a h))*m := by
  let t := fun p : (X → S) × S => test (cover a p.1 x) (cover a p.1)
  have e := reindex (product hs ss) (ClassicalStep.exchange x) (ClassicalStep.exchange x)
    (ClassicalStep.exchange_twice x) (ClassicalStep.exchange_twice x) t
  rw [prodSum,prodSum] at e
  have r (h : X → S) (s : S) : cover a (ClassicalStep.put h x s) = cover (save a x s) h := by
    funext z
    by_cases same : z = x <;> simp [cover,save,ClassicalStep.put,same]
  have v (h : X → S) (s : S) :
      cover a (ClassicalStep.put h x s) x = (a x).getD s := by simp [cover,ClassicalStep.put]
  simp only [t,ClassicalStep.exchange,v,r,constant,ss.size] at e
  rw [commute,e]
  simp only [Nat.mul_comm m,← scale]

def known (a : Cache X S Y) := fun x => (a.recorded x).map Prod.fst
def seen (a : Cache X S Y) := fun x => (a.recorded x).isSome
def mark (u : X → Bool) (x : X) := fun z => if z = x then true else u z

def eval (h : X → S) (g : S → Y) (u : X → Bool) {q f : Nat} (p : Client X S Y q f) : Nat :=
  match p with
  | .stop none => 0
  | .stop (some (x,y)) => bit (u x = true ∧ g (h x) = y)
  | .expand s k => eval h g u (k (g s))
  | .read x k => eval h g (mark u x) (k (h x))

variable (hs : Space (X → S) n) (gs : Space (S → Y) l)
variable (ss : Space S m) (ys : Space Y d)

def count (a : Cache X S Y) (p : Client X S Y q f) :=
  total hs.xs fun h => total gs.xs fun g =>
    eval (cover (known a) h) (cover a.image g) (seen a) p

theorem expandCount (a : Cache X S Y) (s : S) (k : Y → Client X S Y q f) :
    total ys.xs (fun y => count hs gs (put a s y) (k ((a.image s).getD y))) =
      count hs gs a (.expand s k)*d := by
  unfold count
  rw [commute,scale]
  apply eqSum
  intro h
  exact refresh gs ys a.image s (fun y g => eval (cover (known a) h) g (seen a) (k y))

private theorem look (a : Cache X S Y) (ok : consistent a) (x : X) (s : S) (y : Y) :
    let u := lookup a x s y
    let t := (known a x).getD s
    u.1 = t ∧ known u.2 = save (known a) x s ∧
    u.2.image = save a.image t y ∧ seen u.2 = mark (seen a) x := by
  cases e : a.recorded x with
  | none =>
    simp only [lookup,e,known,Option.map_none,Option.getD_none]
    refine ⟨trivial,?_,rfl,?_⟩ <;> funext z <;>
      by_cases hz : z = x <;> simp [known,save,mark,seen,hz,e]
  | some v =>
    rcases v with ⟨u,w⟩
    have i := ok _ _ _ e
    simp only [lookup,e,known,Option.map_some,Option.getD_some]
    refine ⟨trivial,?_,?_,?_⟩ <;> funext z
    · by_cases hz : z = x <;> simp [known,save,hz,e]
    · by_cases hz : z = u <;> simp [save,hz,i]
    · by_cases hz : z = x <;> simp [seen,mark,hz,e]

theorem readCount (a : Cache X S Y) (ok : consistent a) (x : X)
    (k : S → Client X S Y q f) :
    total ss.xs (fun s => total ys.xs (fun y =>
      count hs gs (lookup a x s y).2 (k (lookup a x s y).1))) =
      count hs gs a (.read x k)*m*d := by
  let t := fun s h => total gs.xs (fun g =>
    eval h (cover a.image g) (mark (seen a) x) (k s))
  have outer : total ss.xs (fun s => total hs.xs (fun h =>
      t ((known a x).getD s) (cover (save (known a) x s) h))) =
      count hs gs a (.read x k)*m := refresh hs ss (known a) x t
  rw [← outer,scale]
  apply eqSum
  intro s
  unfold count
  rw [commute,scale]
  apply eqSum
  intro h
  let u := (known a x).getD s
  let w := cover (save (known a) x s) h
  have inner := refresh gs ys a.image u
    (fun _ g => eval w g (mark (seen a) x) (k u))
  apply Eq.trans _ inner
  apply eqSum
  intro y
  have ⟨e,i,j,r⟩ := look a ok x s y
  rw [e,i,j,r]

private theorem last (a : Cache X S Y) (ok : consistent a) (out : Option (X × Y))
    (h : X → S) (g : S → Y) :
    eval (cover (known a) h) (cover a.image g) (seen a)
      (.stop (q := q) (f := f) out) = bit (accepted a out) := by
  rcases out with _|⟨x,y⟩
  · simp [eval,bit,accepted]
  cases e : a.recorded x with
  | none => simp [eval,seen,e,accepted,bit]
  | some v =>
    rcases v with ⟨s,z⟩
    simp [eval,seen,known,e,cover,ok _ _ _ e,accepted,bit]

theorem fullTables (p : Client X S Y q f) (a : Cache X S Y) (ok : consistent a) :
    wins ss ys false p a*(n*l) = count hs gs a p * volume m d q f := by
  induction p generalizing a with
  | @stop q f out =>
    simp only [count,last (q := q) (f := f) a ok,constant,hs.size,gs.size,wins,bit]
    split <;> simp [Nat.mul_comm]
  | @expand q f s k ih =>
    rw [wins,scale]
    simp only [fun y => ih ((a.image s).getD y) (put a s y) (afterExpand ok s y),← scale,
      expandCount]
    unfold volume
    rw [Nat.pow_succ]
    ac_rfl
  | @read q f x k ih =>
    rw [wins]
    simp only [Bool.false_and,Bool.false_eq_true,if_false,scale]
    have e (s : S) (y : Y) := ih (lookup a x s y).1 _ (afterRead ok x s y)
    simp only [e,← scale,readCount hs gs ss ys a ok]
    unfold volume
    rw [Nat.pow_succ]
    ac_rfl

#print axioms refresh
#print axioms fullTables

end
end LatticePost.Bridge
