import LatticePost
import Space

/-!
Section 5, classical case. Work with integer success counts. The same number
of random choices is reserved in both games, including unused attempts.
-/
namespace LatticePost.ClassicalGame
open PointMass ClassicalStep
variable {A B X V D M O : Type} {n m : Nat}

def gap (a b : Nat) := (a-b)+(b-a)

theorem triangle (a b c : Nat) : gap a c ≤ gap a b + gap b c := by unfold gap; omega

theorem gapBound {a b k : Nat} (ha : a ≤ k) (hb : b ≤ k) : gap a b ≤ k := by
  unfold gap; omega

theorem gapScale (a b c : Nat) : gap (c*a) (c*b) = c * gap a b := by
  unfold gap
  rw [Nat.mul_add, Nat.mul_sub, Nat.mul_sub]

theorem gapSum (xs : List A) (f g : A → Nat) :
    gap (total xs f) (total xs g) ≤ total xs (fun x => gap (f x) (g x)) := by
  induction xs with
  | nil => simp [total,gap]
  | cons x xs ih => simp only [total]; unfold gap at *; omega

theorem gapUniform (xs : List A) (f g : A → Nat) (k : Nat) (h : ∀ x, gap (f x) (g x) ≤ k) :
    gap (total xs f) (total xs g) ≤ xs.length*k := by
  apply Nat.le_trans (gapSum xs f g)
  simpa only [constant] using (monotone xs (g := fun _ => k) h)

theorem boundSum (xs : List A) (f : A → Nat) (k : Nat) (h : ∀ x, f x ≤ k) :
    total xs f ≤ xs.length*k := by
  simpa only [constant] using (monotone xs (g := fun _ => k) h)

theorem scaleL (xs : List A) (f : A → Nat) (c : Nat) :
    c * total xs f = total xs (fun x => c * f x) := by
  rw [Nat.mul_comm, scale]
  simp only [Nat.mul_comm c]

theorem prodSum (a : Space A n) (b : Space B m) (f : A × B → Nat) :
    total (product a b).xs f = total a.xs (fun x => total b.xs (fun y => f (x,y))) := by
  suffices h : ∀ xs : List A, total (xs.flatMap fun x => b.xs.map fun y => (x,y)) f =
      total xs (fun x => total b.xs (fun y => f (x,y))) from h _
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,sumAppend,sumMap,ih,total]

theorem reindex (a : Space A n) (f g : A → A) (gf : ∀ x, g (f x) = x)
    (fg : ∀ x, f (g x) = x) (test : A → Nat) :
    total a.xs (fun x => test (f x)) = total a.xs test := by
  have asSum (xs : List A) : total xs test = (xs.map test).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [total,ih]
  rw [← sumMap,asSum,asSum]
  exact ((permute f g gf fg a.xs a.once a.all).map test).sum_nat

/-- Arbitrary adaptive final binary tests. An attempt returns a success or a
    single generic rejection. The continuation has no access to its private coins. -/
inductive Play (X V M O : Type) where
  | stop (win : Bool)
  | ask (x : X) (next : V → Play X V M O)
  | sign (msg : M) (next : Option O → Play X V M O)

def Fits : Play X V M O → Nat → Nat → Prop
  | .stop _, _, _ => True
  | .ask _ k, q, t => 0 < q ∧ ∀ v, Fits (k v) (q-1) t
  | .sign _ k, q, t => 0 < t ∧ ∀ v, Fits (k v) q (t-1)

abbrev Table (X V : Type) := X → V
abbrev Step (X V D M O : Type) :=
  M → D → V → Table X V → Option O × Table X V

structure Rules (X V D M O : Type) where
  point : M → D → X
  check : M → D → V → Option O

def real (r : Rules X V D M O) : Step X V D M O :=
  fun msg d _ h => (r.check msg d (h (r.point msg d)), h)

variable [DecidableEq X]

def send (x : X) (v : V) (o : Option O) (h : Table X V) : Option O × Table X V :=
  (o, match o with | none => h | some _ => put h x v)

def fresh (r : Rules X V D M O) : Step X V D M O :=
  fun msg d v h => send (r.point msg d) v (r.check msg d v) h

def ways (ds : List D) (vs : List V) (t : Nat) := (ds.length * vs.length)^t

theorem more (ds : List D) (vs : List V) (t : Nat) :
    ways ds vs (t+1) = ds.length * (vs.length * ways ds vs t) := by
  unfold ways
  rw [Nat.pow_succ, Nat.mul_comm, Nat.mul_assoc]

/-- An early stop counts all unused tapes. Real signing ignores the extra
    independent seed, so it has the same denominator as simulated signing. -/
def score (ds : List D) (vs : List V) (s : Step X V D M O) :
    Play X V M O → Nat → Table X V → Nat
  | .stop win, t, _ => if win then ways ds vs t else 0
  | .ask x k, t, h => score ds vs s (k (h x)) t h
  | .sign msg k, t, h => total ds fun d => total vs fun v =>
    let a := s msg d v h
    score ds vs s (k a.1) (t-1) a.2

omit [DecidableEq X] in
theorem scoreLe (ds : List D) (vs : List V) (s : Step X V D M O) (p : Play X V M O)
    (q t : Nat) (fit : Fits p q t) (h : Table X V) :
    score ds vs s p t h ≤ ways ds vs t := by
  induction p generalizing q t h with
  | stop b => rw [score]; split <;> omega
  | ask x k ih =>
    rw [Fits] at fit
    exact ih _ _ _ (fit.2 (h x)) h
  | sign msg k ih =>
    rw [Fits] at fit
    cases t with
    | zero => exact False.elim (Nat.lt_irrefl 0 fit.1)
    | succ t =>
      rw [score,more]
      apply boundSum
      intro d
      apply boundSum
      intro v
      exact ih _ _ _ (fit.2 _) _

def Atom (ds : List D) (point : D → X) (b : Nat) : Prop :=
  ∀ x, total ds (fun d => bit (point d = x)) ≤ b

/-- A successful write overwrites the same location in both tables. -/
private theorem offSend (x : X) (v : V) (o : Option O) (h g : Table X V) (y : X)
    (same : h y = g y) : (send x v o h).2 y = (send x v o g).2 y := by
  cases o <;> simp [send,put,same]

/-- A changed entry can affect a simulated suffix only via a read. Bound
    the sum over a fresh draw BEFORE testing rejection. The two executions
    may make different adaptive choices after their first differing answer. -/
theorem suffix (r : Rules X V D M O) (ds : List D) (vs : List V)
    (point : D → X) (b : Nat) (atom : Atom ds point b)
    (p : Play X V M O) (q t : Nat) (fit : Fits p q t)
    (h : Table X V) (g : D → Table X V)
    (off : ∀ d x, point d ≠ x → h x = g d x) :
    total ds (fun d => gap (score ds vs (fresh r) p t h)
      (score ds vs (fresh r) p t (g d))) ≤ q*b*ways ds vs t := by
  induction p generalizing q t h g with
  | stop win => simp [score,gap,constant]
  | ask x k ih =>
    rw [Fits] at fit
    cases q with
    | zero => exact False.elim (Nat.lt_irrefl 0 fit.1)
    | succ q =>
      have tail := ih (h x) q t (fit.2 _) h g off
      have hit := Nat.mul_le_mul_right (ways ds vs t) (atom x)
      rw [scale] at hit
      rw [Nat.succ_mul,Nat.add_mul]
      apply Nat.le_trans _ (Nat.add_le_add tail hit)
      rw [← plus]
      apply monotone
      intro d
      simp only [score]
      by_cases same : point d = x
      · simp only [bit,if_pos same,Nat.one_mul]
        apply Nat.le_trans _ (Nat.le_add_left _ _)
        exact gapBound (scoreLe _ _ _ _ _ _ (fit.2 _) _) (scoreLe _ _ _ _ _ _ (fit.2 _) _)
      · rw [← off d x same]
        exact Nat.le_add_right _ _
  | sign msg k ih =>
    rw [Fits] at fit
    cases t with
    | zero => exact False.elim (Nat.lt_irrefl 0 fit.1)
    | succ t =>
      let next := fun (d : D) (v : V) (a : Table X V) =>
        score ds vs (fresh r) (k (r.check msg d v)) t (fresh r msg d v a).2
      let cost := fun (i : D) (d : D) (v : V) => gap (next d v h) (next d v (g i))
      have localBound (d : D) (v : V) : total ds (fun i => cost i d v) ≤ q*b*ways ds vs t := by
        apply ih (r.check msg d v) q t (fit.2 _) (fresh r msg d v h).2
          (fun i => (fresh r msg d v (g i)).2)
        intro i y hy
        exact offSend _ _ _ _ _ _ (off i y hy)
      have first (i : D) :
          gap (score ds vs (fresh r) (.sign msg k) (t+1) h)
            (score ds vs (fresh r) (.sign msg k) (t+1) (g i)) ≤
            total ds (fun d => total vs (cost i d)) := by
        rw [score,score]
        apply Nat.le_trans (gapSum _ _ _)
        exact monotone ds (fun _ => gapSum _ _ _)
      apply Nat.le_trans (monotone ds first)
      rw [commute ds ds (fun i d => total vs (cost i d)), more,
        show q*b*(ds.length*(vs.length*ways ds vs t)) =
          ds.length*(vs.length*(q*b*ways ds vs t)) by ac_rfl]
      apply boundSum
      intro d
      rw [commute ds vs (fun i => cost i d)]
      exact boundSum _ _ _ (localBound d)

#print axioms suffix


/-- The weight of a private prefix depends only on the table locations
    actually read so far. Its mass is never divided out. -/
def Local (past : List X) (w : Table X V → Nat) : Prop :=
  ∀ h g, (∀ x ∈ past, h x = g x) → w h = w g

def weighted (xs : List A) (w f : A → Nat) := total xs (fun x => w x * f x)

theorem weightedSum (xs : List A) (w : A → Nat) (ys : List B) (f : B → A → Nat) :
    weighted xs w (fun x => total ys (fun y => f y x)) =
    total ys (fun y => weighted xs w (f y)) := by
  unfold weighted
  rw [commute ys xs (fun y x => w x * f y x)]
  simp only [scaleL]

theorem weightedLe (xs : List A) (w f : A → Nat) (c : Nat) (le : ∀ x, f x ≤ c) :
    weighted xs w f ≤ total xs w * c := by
  rw [scale]
  exact monotone xs (fun x => Nat.mul_le_mul_left _ (le x))

variable [DecidableEq V]

def restrict (w : Table X V → Nat) (x : X) (v : V) (h : Table X V) :=
  if v = h x then w h else 0

omit [DecidableEq X] in
theorem restrictLocal {past : List X} {w : Table X V → Nat} (hw : Local past w)
    (x : X) (v : V) : Local (x::past) (restrict w x v) := by
  intro h g eq
  unfold restrict
  rw [eq x (by simp), hw h g (fun i hi => eq i (List.mem_cons_of_mem _ hi))]

private theorem single [DecidableEq A] (xs : List A) (a : A) (f : A → Nat) :
    total xs (fun i => if i = a then f i else 0) = xs.count a * f a := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total,ih,List.count_cons,Nat.add_mul]
    by_cases h : x = a
    · subst x; simp [Nat.add_comm]
    · simp [h]

omit [DecidableEq X] in
theorem splitQuery (hs : List (Table X V)) (vs : Space V n)
    (w : Table X V → Nat) (x : X) (f : V → Table X V → Nat) :
    weighted hs w (fun h => f (h x) h) =
      total vs.xs (fun v => weighted hs (restrict w x v) (f v)) := by
  unfold weighted
  rw [commute vs.xs hs (fun v h => restrict w x v h * f v h)]
  apply congrArg (total hs)
  funext h
  have e (v : V) : restrict w x v h * f v h =
      if v = h x then w h * f v h else 0 := by unfold restrict; split <;> simp
  simp only [e]
  rw [single vs.xs (h x) (fun v => w h * f v h), vs.once.count, if_pos (vs.all _), Nat.one_mul]

omit [DecidableEq X] in
theorem branchGap (hs : List (Table X V)) (vs : Space V n)
    (w : Table X V → Nat) (x : X) (f g : V → Table X V → Nat) (size err : Nat)
    (each : ∀ v, gap (weighted hs (restrict w x v) (f v))
      (weighted hs (restrict w x v) (g v)) * size ≤ total hs (restrict w x v) * err) :
    gap (weighted hs w (fun h => f (h x) h)) (weighted hs w (fun h => g (h x) h))
      * size ≤ total hs w * err := by
  rw [splitQuery hs vs w x f, splitQuery hs vs w x g]
  apply Nat.le_trans (Nat.mul_le_mul_right size (gapSum _ _ _))
  have parts : total hs w = total vs.xs (fun v => total hs (restrict w x v)) := by
    simpa only [weighted, Nat.mul_one] using splitQuery hs vs w x (fun _ _ => 1)
  rw [parts, scale, scale]
  exact monotone vs.xs each

omit [DecidableEq V] in
theorem exchangeCount (hs : Space (Table X V) n) (vs : Space V m)
    (past : List X) (w : Table X V → Nat) (hw : Local past w)
    (x : X) (hx : x ∉ past) (f : V → Table X V → Nat) :
    weighted hs.xs w (fun h => total vs.xs (fun _ => f (h x) h)) =
    weighted hs.xs w (fun h => total vs.xs (fun v => f v (put h x v))) := by
  let test := fun p : Table X V × V => w p.1 * f p.2 (put p.1 x p.2)
  have eq (p : Table X V × V) : test (exchange x p) = w p.1 * f (p.1 x) p.1 := by
    have loc : w (exchange x p).1 = w p.1 := by
      apply hw
      intro y hy
      have ne : y ≠ x := fun e => hx (e ▸ hy)
      simp [exchange,put,ne]
    have twice := congrArg Prod.fst (exchange_twice x p)
    change put (exchange x p).1 x (exchange x p).2 = p.1 at twice
    unfold test
    rw [loc,twice]
    rfl
  have e := reindex (product hs vs) (exchange x) (exchange x) (exchange_twice x)
    (exchange_twice x) test
  rw [prodSum,prodSum] at e
  simpa only [eq,test,weighted,scaleL] using e


/-- Unnormalized count for one attempt with a continuation valued in counts. -/
def round (ds : List D) (vs : List V) (s : Step X V D M O) (msg : M)
    (k : Option O → Table X V → Nat) (h : Table X V) :=
  total ds fun d => total vs fun v =>
    let a := s msg d v h
    k a.1 a.2

def alwaysWrite (r : Rules X V D M O) : Step X V D M O :=
  fun msg d v h => (r.check msg d v,put h (r.point msg d) v)

omit [DecidableEq V] in
private theorem charged (ds : List D) (point : D → X) (past : List X)
    (b : Nat) (atom : Atom ds point b) (f : D → Nat) (limit : Nat)
    (cap : ∀ d, f d ≤ limit) (free : ∀ d, point d ∉ past → f d = 0) :
    total ds f ≤ past.length*b*limit := by
  have hits : total ds (fun d => bit (point d ∈ past)) ≤ past.length*b := by
    clear free
    induction past with
    | nil => simp [bit, constant]
    | cons x rest ih =>
      rw [List.length_cons, Nat.succ_mul]
      apply Nat.le_trans _ (Nat.add_le_add ih (atom x))
      rw [← plus]
      apply monotone
      intro d
      simp only [bit,List.mem_cons]
      split <;> split <;> split <;> first | omega | grind
  apply Nat.le_trans _ (Nat.mul_le_mul_right limit hits)
  rw [scale]
  apply monotone
  intro d
  by_cases e : point d ∈ past
  · simpa only [bit, if_pos e, Nat.one_mul] using cap d
  · simp [free _ e]

omit [DecidableEq V] in
theorem firstChange (hs : Space (Table X V) n) (vs : Space V m)
    (ds : List D) (r : Rules X V D M O) (msg : M) (past : List X)
    (w : Table X V → Nat) (hw : Local past w)
    (b : Nat) (atom : Atom ds (r.point msg) b) (k : Option O → Table X V → Nat)
    (limit : Nat) (cap : ∀ o h, k o h ≤ limit) :
    gap (weighted hs.xs w (round ds vs.xs (real r) msg k))
        (weighted hs.xs w (round ds vs.xs (alwaysWrite r) msg k)) ≤
      past.length*b*(total hs.xs w * (vs.xs.length*limit)) := by
  let f := fun d v => k (r.check msg d v)
  let a := fun d (h : Table X V) => total vs.xs fun _ => f d (h (r.point msg d)) h
  let c := fun d (h : Table X V) => total vs.xs fun v => f d v (put h (r.point msg d) v)
  change gap (weighted _ _ (fun h => total ds (fun d => a d h)))
    (weighted _ _ (fun h => total ds (fun d => c d h))) ≤ _
  rw [weightedSum _ _ _ a,weightedSum _ _ _ c]
  apply Nat.le_trans (gapSum _ _ _)
  apply charged ds _ past b atom
  · intro d
    apply gapBound
    · exact weightedLe _ _ _ _ (fun _ => boundSum _ _ _ (fun _ => cap _ _))
    · exact weightedLe _ _ _ _ (fun _ => boundSum _ _ _ (fun _ => cap _ _))
  · intro d hd
    have e : weighted hs.xs w (a d) = weighted hs.xs w (c d) :=
      exchangeCount hs vs past w hw _ hd (f d)
    rw [e]
    simp [gap]

omit [DecidableEq V] in
theorem secondChange (hs : Space (Table X V) n) (vs : Space V m)
    (ds : List D) (r : Rules X V D M O) (msg : M)
    (w : Table X V → Nat) (b : Nat) (atom : Atom ds (r.point msg) b)
    (next : Option O → Play X V M O) (q t : Nat) (fit : Fits (next none) q t) :
    let k := fun o => score ds vs.xs (fresh r) (next o) t
    gap (weighted hs.xs w (round ds vs.xs (alwaysWrite r) msg k))
        (weighted hs.xs w (round ds vs.xs (fresh r) msg k)) ≤
      q*b*(total hs.xs w * (vs.xs.length*ways ds vs.xs t)) := by
  intro k
  let a := fun h d v => k (r.check msg d v) (put h (r.point msg d) v)
  let c := fun h d v => k (r.check msg d v) (fresh r msg d v h).2
  have changeOne (h : Table X V) (v : V) :
      gap (total ds (fun d => a h d v)) (total ds (fun d => c h d v)) ≤
        q*b*ways ds vs.xs t := by
    have tail := suffix r ds vs.xs _ b atom _ q t fit h
      (fun d => put h (r.point msg d) v) (by
        intro d x ne
        simp [put,Ne.symm ne])
    apply Nat.le_trans (gapSum _ _ _)
    apply Nat.le_trans _ tail
    apply monotone
    intro d
    change gap (k (r.check msg d v) (put h (r.point msg d) v))
      (k (r.check msg d v) (send (r.point msg d) v (r.check msg d v) h).2) ≤
        gap (k none h) (k none (put h (r.point msg d) v))
    cases r.check msg d v <;> simp only [send,gap] <;> omega
  have byTable (h : Table X V) :
      gap (round ds vs.xs (alwaysWrite r) msg k h) (round ds vs.xs (fresh r) msg k h)
        ≤ vs.xs.length * (q*b*ways ds vs.xs t) := by
    change gap (total ds (fun d => total vs.xs (a h d))) (total ds (fun d => total vs.xs (c h d))) ≤ _
    rw [commute ds vs.xs (a h),commute ds vs.xs (c h)]
    exact gapUniform _ _ _ _ (changeOne h)
  unfold weighted
  apply Nat.le_trans (gapSum _ _ _)
  rw [show q*b*(total hs.xs w * (vs.xs.length*ways ds vs.xs t)) =
    total hs.xs w * (vs.xs.length * (q*b*ways ds vs.xs t)) by ac_rfl,scale]
  apply monotone
  intro h
  rw [gapScale]
  exact Nat.mul_le_mul_left _ (byTable h)


omit [DecidableEq V] in
/-- Combined local cost, allowing arbitrary dependence on rejection. -/
theorem localChange (hs : Space (Table X V) n) (vs : Space V m)
    (ds : List D) (r : Rules X V D M O) (msg : M) (past : List X)
    (w : Table X V → Nat) (hw : Local past w) (b : Nat) (atom : Atom ds (r.point msg) b)
    (next : Option O → Play X V M O) (q t : Nat) (fit : ∀ o, Fits (next o) q t) :
    let k := fun o => score ds vs.xs (fresh r) (next o) t
    gap (weighted hs.xs w (round ds vs.xs (real r) msg k))
        (weighted hs.xs w (round ds vs.xs (fresh r) msg k)) ≤
      (past.length+q)*b*(total hs.xs w * (vs.xs.length*ways ds vs.xs t)) := by
  intro k
  have a := firstChange hs vs ds r msg past w hw b atom k (ways ds vs.xs t)
    (fun o h => scoreLe _ _ _ _ _ _ (fit o) h)
  have c := secondChange hs vs ds r msg w b atom next q t (fit none)
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.le_trans (triangle _ _ _) (Nat.add_le_add a c)

omit [DecidableEq X] in
theorem realBranch (hs : Space (Table X V) n) (vs : Space V m)
    (ds : List D) (r : Rules X V D M O) (msg : M) (past : List X)
    (w : Table X V → Nat) (hw : Local past w)
    (f g : Option O → Table X V → Nat) (err : Nat)
    (tails : ∀ o x u, Local (x::past) u →
      gap (weighted hs.xs u (f o)) (weighted hs.xs u (g o)) * ds.length ≤
        total hs.xs u * err) :
    gap (weighted hs.xs w (round ds vs.xs (real r) msg f))
        (weighted hs.xs w (round ds vs.xs (real r) msg g)) * ds.length ≤
      ds.length * (vs.xs.length * (total hs.xs w * err)) := by
  let a := fun (k : Option O → Table X V → Nat) d (h : Table X V) =>
    k (r.check msg d (h (r.point msg d))) h
  have branch (d : D) :
      gap (weighted hs.xs w (a f d)) (weighted hs.xs w (a g d)) * ds.length ≤
        total hs.xs w * err :=
    branchGap hs.xs vs w (r.point msg d) (fun v => f (r.check msg d v))
      (fun v => g (r.check msg d v)) _ _ (fun v => tails _ _ _ (restrictLocal hw _ v))
  have expand (k : Option O → Table X V → Nat) :
      weighted hs.xs w (round ds vs.xs (real r) msg k) =
      vs.xs.length * total ds (fun d => weighted hs.xs w (a k d)) := by
    have h : round ds vs.xs (real r) msg k = fun h =>
        vs.xs.length * total ds (fun d => a k d h) := by
      funext h
      rw [scaleL]
      unfold round real
      simp only [a,constant]
    rw [h, ← weightedSum _ _ _ (a k)]
    unfold weighted
    rw [scaleL]
    apply congrArg (total hs.xs)
    funext i
    ac_rfl
  rw [expand, expand, gapScale, Nat.mul_assoc, Nat.mul_left_comm ds.length vs.xs.length]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.mul_le_mul_right _ (gapSum _ _ _))
  rw [scale]
  exact boundSum _ _ _ branch

/-- Prefix induction over the whole adaptive decision tree. External reads
    spend a query. Each real signing read adds one private point to the prefix.
    The potential past.length + 2*q + t never increases along either edge. -/
theorem adaptive (hs : Space (Table X V) n) (vs : Space V m) (ds : List D)
    (r : Rules X V D M O) (b : Nat) (atoms : ∀ msg, Atom ds (r.point msg) b)
    (p : Play X V M O) (q t cap : Nat) (fit : Fits p q t)
    (past : List X) (w : Table X V → Nat) (hw : Local past w)
    (budget : past.length + 2*q + t ≤ cap) :
    gap (weighted hs.xs w (score ds vs.xs (real r) p t))
        (weighted hs.xs w (score ds vs.xs (fresh r) p t)) * ds.length ≤
      total hs.xs w * (ways ds vs.xs t * (t * cap * b)) := by
  induction p generalizing q t past w with
  | stop win => simp [score,gap,weighted]
  | ask x k ih =>
    rw [Fits] at fit
    apply branchGap hs.xs vs w x (fun v => score ds vs.xs (real r) (k v) t)
      (fun v => score ds vs.xs (fresh r) (k v) t)
    intro v
    exact ih v (q-1) t (fit.2 v) _ _ (restrictLocal hw x v) (by simp only [List.length_cons]; omega)
  | sign msg k ih =>
    rw [Fits] at fit
    cases t with
    | zero => exact False.elim (Nat.lt_irrefl 0 fit.1)
    | succ t =>
      let a := fun o => score ds vs.xs (real r) (k o) t
      let c := fun o => score ds vs.xs (fresh r) (k o) t
      have tail := realBranch hs vs ds r msg past w hw a c
        (ways ds vs.xs t * (t * cap * b)) (fun o x u hu =>
          ih o q t (fit.2 o) (x::past) u hu (by simp only [List.length_cons]; omega))
      have one := localChange hs vs ds r msg past w hw b (atoms msg) k q t fit.2
      have chargedSlot := Nat.le_trans one (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right b (show past.length + q ≤ cap by omega)))
      change gap (weighted hs.xs w (round ds vs.xs (real r) msg a))
        (weighted hs.xs w (round ds vs.xs (fresh r) msg c)) * ds.length ≤ _
      apply Nat.le_trans (Nat.mul_le_mul_right _ (triangle _
        (weighted hs.xs w (round ds vs.xs (real r) msg c)) _))
      rw [Nat.add_mul]
      apply Nat.le_trans (Nat.add_le_add tail (Nat.mul_le_mul_right ds.length chargedSlot))
      apply Nat.le_of_eq
      rw [more, Nat.succ_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      ac_rfl

/-- Absolute difference in winning counts over the full random function.
    Divide by table count and tape count, then by the mask-space size. -/
theorem fixedSetup (hs : Space (Table X V) n) (vs : Space V m) (ds : List D)
    (r : Rules X V D M O) (b : Nat) (atoms : ∀ msg, Atom ds (r.point msg) b)
    (p : Play X V M O) (q t : Nat) (fit : Fits p q t) :
    gap (total hs.xs (score ds vs.xs (real r) p t))
        (total hs.xs (score ds vs.xs (fresh r) p t)) * ds.length ≤
      n * (ways ds vs.xs t * (t*(2*q+t)*b)) := by
  have h := adaptive hs vs ds r b atoms p q t (2*q+t) fit [] (fun _ => 1)
    (fun _ _ _ => rfl) (by simp)
  simpa only [weighted, Nat.one_mul,constant,Nat.mul_one,hs.size] using h

#print axioms exchangeCount
#print axioms fixedSetup

end LatticePost.ClassicalGame
