import Attempt44

/-! All 33 interval widths. A request may even choose the lower bounds and
digest arbitrarily. Uniform bundles pad unused profiles. The fresh experiment
changes the challenge table only on a release. -/

namespace LatticePost.Sign44
open PointMass
open ClassicalStep (put)
open ClassicalGame (productsExist replaceAt reindex prodSum scaleL boundedMaximum boundSum Atom
  tablesExist Play Step Rules fresh send score)
open Classical
open scoped Lean.Grind
noncomputable section

abbrev Profile := Wire.ProfileId
abbrev width := Codec44.width
def source (i : Profile) := width i + 156

theorem sizes : ∀ i : Profile, 0 < width i ∧ width i * Wide.halfRadix i ≤ 130993 ∧
    667 ≤ source i ∧ source i ≤ 131149 := by decide +kernel

theorem positive (i : Profile) : 0 < source i := Nat.lt_of_lt_of_le (by decide) (sizes i).2.2.1

abbrev Bundle := (i : Profile) → Mask (source i)
abbrev offsets (i : Profile) := tuples 1024 (source i)
private theorem existsBundle : ∃ n, 0 < n ∧ Nonempty (Space Bundle n) :=
  productsExist (B := fun i => Mask (source i)) (m := fun i => source i ^ 1024)
    (digits 33) offsets (fun i _ => ⟨0,positive i⟩)

def count := choose existsBundle
def bundles : Space Bundle count := choice (choose_spec existsBundle).2
theorem nonempty : 0 < bundles.xs.length := bundles.size.symm ▸ (choose_spec existsBundle).1

private def swapAt (i : Profile) (p : Bundle × Mask (source i)) : Bundle × Mask (source i) :=
  (replaceAt (B := fun j => Mask (source j)) p.1 i p.2, p.1 i)

private theorem swapTwice (i : Profile) (p : Bundle × Mask (source i)) :
    swapAt i (swapAt i p) = p := by
  apply Prod.ext
  · funext j
    by_cases e : i = j
    · subst j; simp [swapAt,replaceAt]
    · simp [swapAt,replaceAt,e]
  · simp [swapAt,replaceAt]

/-- Swapping the selected vector with an independent uniform vector
    gives the exact marginal without enumerating the other coordinates. -/
theorem marginal (i : Profile) (test : Mask (source i) → Nat) :
    total bundles.xs (fun d => test (d i)) * (offsets i).xs.length =
      bundles.xs.length * total (offsets i).xs test := by
  have h := reindex (product bundles (offsets i)) (swapAt i) (swapAt i)
    (swapTwice i) (swapTwice i) (fun p => test p.2)
  simp only [prodSum,swapAt,constant,← scaleL] at h
  rw [Nat.mul_comm]
  exact h

structure Msg where
  idx : Profile
  lo : Vec 1024
  mu : Digest

def point (a : Matrix) (m : Msg) (d : Bundle) : Input :=
  (m.mu,encode (image a (draw m.lo (d m.idx))))

def hitsAt (a : Matrix) (m : Msg) (x : Input) :=
  total bundles.xs (fun d => bit (point a m d = x))

private theorem maximumAt (a : Matrix) :
    ∃ z : Msg × Input, ∀ m x, hitsAt a m x ≤ hitsAt a z.1 z.2 := by
  let dummy : Msg × Input := (⟨0,fun _ => 0,fun _ => 0⟩,fun _ => 0,fun _ => 0)
  obtain ⟨z,hz⟩ := boundedMaximum (fun z : Msg × Input => hitsAt a z.1 z.2)
    (bundles.xs.length * 1) (fun _ => boundSum _ _ _ (fun _ => by unfold bit; split <;> omega)) dummy
  exact ⟨z,fun m x => hz (m,x)⟩

def worstAt (a : Matrix) := choose (maximumAt a)
def peak (a : Matrix) := hitsAt a (worstAt a).1 (worstAt a).2
theorem atoms (a : Matrix) (m : Msg) : Atom bundles.xs (point a m) (peak a) :=
  choose_spec (maximumAt a) m

def request (i : Profile) (msg : Seeded.Bytes (Codec44.capacity i)) (mu : Digest) : Msg :=
  ⟨i, lower i msg, mu⟩

def seeds := tuples 32 256
def setups := tuples 4096 8380417

private theorem oracleExists : ∃ n, 0 < n ∧ Nonempty (Space Oracle n) :=
  tablesExist (product (tuples 64 256) (tuples 1024 44)) seeds (fun _ => 0)

def tableCount := Classical.choose oracleExists
def tables : Space Oracle tableCount :=
  Classical.choice (Classical.choose_spec oracleExists).2
theorem tablePositive : 0 < tableCount := (Classical.choose_spec oracleExists).1

def commit (v : Seeds) (h : Oracle) : Option (Input × Signature) → Option Signature × Oracle
  | none => (none,h)
  | some (x,o) => (some o,put h x v)

abbrev Test := Play Input Seeds Msg Signature
abbrev Action := Step Input Seeds Bundle Msg Signature

def honest (a : Matrix) (sk : Secrets) (f : Expand) : Rules Input Seeds Bundle Msg Signature where
  point := point a
  check m d v := check (w := width m.idx) a sk f m.lo (d m.idx) v

def simulated (a : Matrix) (t : Full) (f : Expand) : Action :=
  fun m d v h => commit v h (simulator m.lo (post a t f m.mu)
    (tape (w := width m.idx) (d m.idx) v))

def slide (sk : Secrets) (f : Expand) (p : Bundle × Seeds) : Bundle × Seeds :=
  (fun i => move (w := width i) (displacement sk f p.2) (p.1 i),p.2)

def undoSlide (sk : Secrets) (f : Expand) (p : Bundle × Seeds) : Bundle × Seeds :=
  (fun i => undo (w := width i) (displacement sk f p.2) (p.1 i),p.2)

theorem stepEq (a : Matrix) (sk : Secrets) (f : Expand) (m : Msg)
    (p : Bundle × Seeds) (h : Oracle) :
    fresh (honest a sk f) m p.1 p.2 h =
      simulated a (relation a sk) f m (slide sk f p).1 (slide sk f p).2 h := by
  have eq (x : Input) (v : Seeds) (o : Option Signature) :
      send x v o h = commit v h (bindPoint x o) := by cases o <;> rfl
  rw [fresh, eq]
  exact congrArg (commit p.2 h)
    (profileEq (w := width m.idx) a sk f m.lo m.mu (p.1 m.idx) p.2)

/-- The fresh-seed transition, including its oracle write, can be
    simulated exactly from the unrounded public relation. -/
theorem scoreEq (a : Matrix) (sk : Secrets) (f : Expand)
    (p : Test) (t : Nat) (h : Oracle) :
    score bundles.xs seeds.xs (fresh (honest a sk f)) p t h =
    score bundles.xs seeds.xs (simulated a (relation a sk) f) p t h := by
  induction p generalizing t h with
  | stop b => rfl
  | ask x k ih => exact ih (h x) _ _
  | sign m k ih =>
    let s := simulated a (relation a sk) f
    let test := fun p : Bundle × Seeds =>
      let result := s m p.1 p.2 h
      score bundles.xs seeds.xs s (k result.1) (t-1) result.2
    have perm := reindex (product bundles seeds) (slide sk f) (undoSlide sk f)
      (fun p => by simp only [slide,undoSlide,undoMove])
      (fun p => by simp only [slide,undoSlide,moveUndo]) test
    rw [prodSum,prodSum] at perm
    refine Eq.trans ?_ perm
    rw [score]
    apply congrArg (total bundles.xs)
    funext d
    apply congrArg (total seeds.xs)
    funext v
    have e := stepEq a sk f m (d,v) h
    change fresh (honest a sk f) m d v h = _ at e
    simp only [e]
    exact ih _ _ _

#print axioms marginal
#print axioms scoreEq

end
end LatticePost.Sign44
