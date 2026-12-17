import Std

/-!
LatticePost · sampling proof pilot · Lean 4.22.0

Reference: greyphilosophy/LatticePost @ 3a87c0579aefa0e36aafd0115e7046d815380eae,
docs/security-proof.md §§2–3 and local steps from §5.

Run with Lean 4.22.0 from the directory containing this file.
    lean -DwarningAsError=true LatticePost.lean
Only Std is imported. The final commands print axiom dependencies.

Scope
* fixedHash_injective and uniqueSource cover the uniqueness/interval argument.
* recoverSymbol and recoverHigh check the integer arithmetic of recovery.
* profiles compares the output and retry counts for ideal, independent seeds,
  assuming all remaining checks can be expressed by the same function of the
  seed and response. plansExist and plansNonempty justify the sample space.
* BoundaryExample.maskDependent shows the limit of the independent-seed model.
* ClassicalStep.freshRead, priorHit and rejectedWrite cover local oracle changes
  given transcript locality, a bound on input multiplicity, and a continuation
  independent of the private data of a rejected attempt.

Simulator.lean and Theorem1.lean connect the shared checks to the
expanded-key model and prove the adaptive classical simulation theorem.
The security reductions, quantum queries and implementation remain separate.

The independent-seed experiment uses a full tape (seed, all mask offsets).
The simulator may ignore its pre-drawn seed on a gate failure. Random tapes
are matched by a permutation, including the tapes which end in rejection.
-/
namespace LatticePost

/-- A displacement bounded by β in either direction. -/
abbrev Shift (β : Int) := { d : Int // -β ≤ d ∧ d ≤ β }

/-- An offset in the expanded interval, with exclusive upper endpoint. -/
abbrev Slot (w : Nat) (β : Int) := { i : Int // 0 ≤ i ∧ i < w + 2 * β }

variable {w : Nat} {β : Int}

/-- Relative to the target's lower endpoint, the signer gets i - β + d. -/
def raw (d : Shift β) (i : Slot w β) : Int := i.val - β + d.val

/-- Only the *coupling* wraps. The signer always rejects an out-of-range response. -/
def rotate (d : Shift β) (i : Slot w β) : Slot w β :=
  ⟨if i.val < β - d.val then i.val + w + β + d.val else i.val - β + d.val, by
    have := d.property
    have := i.property
    split <;> omega⟩

def unrotate (d : Shift β) (j : Slot w β) : Slot w β :=
  ⟨if j.val < w + β + d.val then j.val + β - d.val else j.val - w - β - d.val, by
    have := d.property
    have := j.property
    split <;> omega⟩

theorem leftInverse (d : Shift β) (i : Slot w β) :
    unrotate d (rotate d i) = i := by
  apply Subtype.ext
  have := i.property
  simp only [unrotate, rotate]
  split <;> split <;> omega

theorem rightInverse (d : Shift β) (j : Slot w β) :
    rotate d (unrotate d j) = j := by
  apply Subtype.ext
  have := j.property
  simp only [rotate, unrotate]
  split <;> split <;> omega

theorem gate (d : Shift β) (i : Slot w β) :
    (0 ≤ raw d i ∧ raw d i < w) ↔ (rotate d i).val < w := by
  have := d.property
  have := i.property
  simp only [raw, rotate]
  split <;> omega

theorem sameOffset (d : Shift β) (i : Slot w β) (h : 0 ≤ raw d i) :
    raw d i = (rotate d i).val := by
  simp only [raw, rotate] at *
  split <;> omega

/-- A specific in-range response at a fixed seed always has exactly one source. -/
theorem uniqueSource (d : Shift β) (z : Int) (hz : 0 ≤ z ∧ z < w) :
    ∃ i : Slot w β, raw d i = z ∧ ∀ j : Slot w β, raw d j = z → j = i := by
  have := d.property
  refine ⟨⟨z + β - d.val, by omega⟩, ?_, ?_⟩
  · simp only [raw]; omega
  · intro j hj
    apply Subtype.ext
    simp only [raw] at *
    omega

/- Entire response vectors. The shift may depend on the seed and coordinate.
   Each fixed key, profile and framed message can choose its own shift table,
   target origins and postcheck. No independence between coordinates of d is needed. -/
abbrev Vec (n : Nat) := Fin n → Int
abbrev Offsets (n w : Nat) (β : Int) := Fin n → Slot w β
abbrev Tape (Seed : Type) (n w : Nat) (β : Int) := Seed × Offsets n w β

variable {Seed Out : Type} {n : Nat}
variable (disp : Seed → Fin n → Shift β) (low : Vec n)

def forward (t : Tape Seed n w β) : Tape Seed n w β :=
  (t.1, fun k => rotate (disp t.1 k) (t.2 k))

def backward (t : Tape Seed n w β) : Tape Seed n w β :=
  (t.1, fun k => unrotate (disp t.1 k) (t.2 k))

theorem backward_forward (t : Tape Seed n w β) :
    backward disp (forward disp t) = t := by
  simp [backward, forward, leftInverse]

theorem forward_backward (t : Tape Seed n w β) :
    forward disp (backward disp t) = t := by
  simp [backward, forward, rightInverse]

def response (t : Tape Seed n w β) : Vec n :=
  fun k => low k + raw (disp t.1 k) (t.2 k)

/-- A fixed hash may depend arbitrarily on the entire mask, including its origin.
    If the seed and response are transmitted, they uniquely pin down that mask. -/
theorem fixedHash_injective (hash : Offsets n w β → Seed) (x y : Offsets n w β)
    (hseed : hash x = hash y)
    (hz : response disp low (hash x,x) = response disp low (hash y,y)) :
    x = y := by
  rw [hseed] at hz
  funext k
  apply Subtype.ext
  have hk := congrFun hz k
  simp only [response, raw] at hk
  omega

def inBox (w : Nat) (low z : Vec n) : Prop :=
  ∀ k, low k ≤ z k ∧ z k < low k + (w : Int)

def pass (t : Tape Seed n w β) : Prop := ∀ k, (t.2 k).val < (w : Int)

theorem gates_match (t : Tape Seed n w β) :
    inBox w low (response disp low t) ↔ pass (forward disp t) := by
  apply forall_congr'
  intro k
  simp only [response, forward]
  rw [← gate]
  omega

variable (post : Seed → Vec n → Option Out)

/-- This is the *independent*-seed game, after writing further checks as a
    common function of seed and response. None means rejection. -/
noncomputable def signer (t : Tape Seed n w β) : Option Out := by
  classical
  exact if inBox w low (response disp low t)
        then post t.1 (response disp low t) else none

noncomputable def simulator (t : Tape Seed n w β) : Option Out := by
  classical
  exact if pass t then post t.1 (fun k => low k + (t.2 k).val) else none

theorem attempt (t : Tape Seed n w β) :
    signer disp low post t = simulator low post (forward disp t) := by
  unfold signer simulator
  rw [gates_match]
  by_cases h : pass (forward disp t)
  · rw [if_pos h, if_pos h]
    have hbox := (gates_match disp low t).mpr h
    have heq : response disp low t = fun k => low k + ((forward disp t).2 k).val := by
      funext k
      have hk := (hbox k).1
      simp only [response] at hk ⊢
      rw [sameOffset _ _ (by omega)]
      rfl
    rw [heq]
    rfl
  · rw [if_neg h, if_neg h]

/-- Reindexing a complete duplicate-free list by a bijection preserves multiplicity. -/
theorem permute {A : Type} (f g : A → A)
    (gf : ∀ a, g (f a) = a) (fg : ∀ a, f (g a) = a)
    (xs : List A) (once : xs.Nodup) (all : ∀ a, a ∈ xs) :
    (xs.map f).Perm xs := by
  classical
  have distinct : (xs.map f).Nodup := by
    unfold List.Nodup at *
    rw [List.pairwise_map]
    apply once.imp
    intro a b h hab
    apply h
    calc
      a = g (f a) := (gf a).symm
      _ = g (f b) := congrArg g hab
      _ = b := gf b
  apply List.perm_iff_count.mpr
  intro a
  have hm : a ∈ xs.map f := List.mem_map.mpr ⟨g a, all _, fg a⟩
  rw [distinct.count, once.count, if_pos hm, if_pos (all a)]

/-- Every event has exactly the same number of favorable tapes in a uniform
    enumeration. The denominator is the same list length on both sides. -/
theorem equalCounts {A B : Type} (f g : A → A)
    (gf : ∀ a, g (f a) = a) (fg : ∀ a, f (g a) = a)
    (left right : A → B) (equal : ∀ a, left a = right (f a))
    (xs : List A) (once : xs.Nodup) (all : ∀ a, a ∈ xs) (event : B → Bool) :
    (xs.map left).countP event = (xs.map right).countP event := by
  have eq : left = right ∘ f := funext equal
  rw [eq, ← List.map_map]
  exact ((permute f g gf fg xs once all).map right).countP_eq event

theorem oneAttempt_counts (xs : List (Tape Seed n w β))
    (once : xs.Nodup) (all : ∀ a, a ∈ xs) (event : Option Out → Bool) :
    (xs.map (signer disp low post)).countP event =
    (xs.map (simulator low post)).countP event :=
  equalCounts _ _ (backward_forward disp) (forward_backward disp)
    _ _ (attempt disp low post) xs once all event

/-- A finite pre-drawn sequence models independent retries. Return the number
    of attempts used and the first success. On exhaustion return (cap, none). -/
def firstSuccess {A : Type} (step : A → Option Out) : List A → Nat × Option Out
  | [] => (0, none)
  | a :: tail =>
    match step a with
    | some o => (1, some o)
    | none =>
      let next := firstSuccess step tail
      (next.1 + 1, next.2)

theorem retries (ts : List (Tape Seed n w β)) :
    firstSuccess (signer disp low post) ts =
    firstSuccess (simulator low post) (ts.map (forward disp)) := by
  induction ts with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons, firstSuccess, attempt, ih]

/-- Both profiles, including 512 attempts, are instances of this theorem.
    The entire pre-drawn sequence has a two-sided inverse, independent of
    which prefix is eventually used. -/
theorem capped_counts (cap : Nat) (xs : List (Fin cap → Tape Seed n w β))
    (once : xs.Nodup) (all : ∀ a, a ∈ xs) (event : Nat × Option Out → Bool) :
    (xs.map (fun seq => firstSuccess (signer disp low post) (List.ofFn seq))).countP event =
    (xs.map (fun seq => firstSuccess (simulator low post) (List.ofFn seq))).countP event := by
  apply equalCounts (fun seq i => forward disp (seq i)) (fun seq i => backward disp (seq i))
  · intro seq; funext i; exact backward_forward disp _
  · intro seq; funext i; exact forward_backward disp _
  · intro seq
    rw [retries]
    apply congrArg (firstSuccess (simulator low post))
    apply List.ext_getElem <;> simp
  · exact once
  · exact all

/-- ML-DSA-65 high digit with q = 16·523776+1, including the wraparound cell. -/
def high (x : Int) : Int := ((x % 8380417 + 261887) / 523776) % 16

def lowPart (x : Int) : Int :=
  let v := x % 8380417 - 523776 * high x
  if v > 4190208 then v - 8380417 else v

private def rounded (x : Int) : Int :=
  if x % 8380417 > 8118528 then 0 else (x % 8380417 + 261887) / 523776

private theorem high_eq (x : Int) : high x = rounded x := by
  unfold high rounded
  split <;> omega

private theorem wrap (r e : Int) (he : -261888 < e ∧ e < 261888) :
    (r + e) % 8380417 = r % 8380417 + e ∨
      (r + e) % 8380417 = r % 8380417 + e - 8380417 ∨
      (r + e) % 8380417 = r % 8380417 + e + 8380417 := by
    have h : (r + e) / 8380417 = r / 8380417 ∨
        (r + e) / 8380417 = r / 8380417 + 1 ∨
        (r + e) / 8380417 = r / 8380417 - 1 := by omega
    rcases h with h|h|h <;> omega

theorem highStable (r : Int) (e : Shift 196)
    (guardLo : -261692 < lowPart r) (guardHi : lowPart r < 261692) :
    high (r + e.val) = high r := by
  have := e.property
  have carry := wrap r e.val (by omega)
  simp only [lowPart, high_eq, rounded] at *
  rcases carry with h|h|h <;> split at guardLo <;> split at guardHi <;> split <;> omega

/-- FIPS 204 Algorithm 40 at ML-DSA-65 parameters, with a Boolean hint. -/
def useHint (h : Bool) (x : Int) : Int :=
  if h then
    if lowPart x > 0 then (high x + 1) % 16 else (high x - 1) % 16
  else high x

private theorem cyclicUp (x : Int) :
    (high x + 1) % 16 = if high x = 15 then 0 else high x + 1 := by
  unfold high
  split <;> omega

private theorem cyclicDown (x : Int) :
    (high x - 1) % 16 = if high x = 0 then 15 else high x - 1 := by
  unfold high
  split <;> omega

set_option maxHeartbeats 2000000 in
theorem hintCorrect (x u : Int) (hu : -261888 < u ∧ u < 261888) :
    useHint (decide (high x ≠ high (x + u))) x = high (x + u) := by
  by_cases h : high x = high (x + u)
  · simp [useHint, h]
  simp only [useHint, decide_eq_true h, if_true, cyclicUp, cyclicDown]
  have carry := wrap x u hu
  simp only [lowPart, high_eq, rounded] at h ⊢
  rcases carry with hc|hc|hc <;> split at h <;> split at h <;>
    (repeat' first | omega | split)

/-- The accepted coefficient check suffices for the verifier to recover
    D(Ay) from x = r + v, given r = Ay - e. Here e models c·s₂ and v models c·t₀.
    This result is about integers, conditional on the indicated ring identities. -/
theorem recoverHigh (r v : Int) (e : Shift 196)
    (hlo : -261692 < lowPart r) (hhi : lowPart r < 261692)
    (hv : -261888 < v ∧ v < 261888) :
    useHint (decide (high (r + v) ≠ high r)) (r + v) = high (r + e.val) := by
  have hc := hintCorrect (r + v) (-v) (by omega)
  have cancel : r + v + -v = r := by omega
  rw [cancel] at hc
  rw [hc, highStable r e hlo hhi]

/-- Recovery profiles are identified by their fixed payload size. -/
inductive Profile where
  | bytes160 | bytes320 | bytes413
  deriving DecidableEq

def width : Profile → Nat
  | .bytes160 => 524091
  | .bytes320 => 262045
  | .bytes413 => 174697

def half : Profile → Int
  | .bytes160 => 1
  | .bytes320 => 2
  | .bytes413 => 3

/- The base-six code fits exactly 413 whole bytes, with unused words. -/
set_option exponentiation.threshold 5000 in
theorem sixCapacity : (256 : Nat)^413 < 6^1280 ∧ (6 : Nat)^1280 < 256^414 ∧
    width .bytes413 * 3 = 524091 ∧ width .bytes413 + 2 * 196 = 175089 := by
  decide +kernel

def origin (b : Profile) (j : Int) : Int :=
  (j - half b) * (width b : Int) + (if j - half b ≥ 0 then 1 else 0)
def symbol (b : Profile) (z : Int) : Int :=
  (z - (if z > 0 then 1 else 0)) / (width b : Int) + half b

theorem recoverSymbol (b : Profile) (j z : Int) (hj : 0 ≤ j ∧ j < 2 * half b)
    (hz : origin b j ≤ z ∧ z < origin b j + (width b : Int)) :
    z ≠ 0 ∧ -((width b : Int) * half b) ≤ z ∧ z ≤ (width b : Int) * half b ∧
    symbol b z = j := by
  cases b <;> simp [origin, width, half, symbol] at * <;>
    split at hz <;> split <;> omega

abbrev Seeds := Fin 48 → Fin 256
abbrev Plan (b : Profile) := Fin 512 → Tape Seeds 1280 (width b) 196

/-- Exact counts for all profiles. All postchecks are shared, and the seed
    is drawn independently of the mask on each attempt. -/
theorem profiles (b : Profile) (d : Seeds → Fin 1280 → Shift 196) (lo : Vec 1280)
    (check : Seeds → Vec 1280 → Option Out)
    (plans : List (Plan b)) (once : plans.Nodup) (all : ∀ p, p ∈ plans)
    (event : Nat × Option Out → Bool) :
    (plans.map (fun seq => firstSuccess (signer d lo check) (List.ofFn seq))).countP event =
    (plans.map (fun seq => firstSuccess (simulator lo check) (List.ofFn seq))).countP event :=
  capped_counts d lo check 512 plans once all event

namespace BoundaryExample
/- A toy mask-dependent choice of displacement breaks the naive extension
   of the independent-seed gate argument. This is not an attack on LatticePost. -/
def draws : List (Slot 2 1) := [⟨0,by decide⟩, ⟨1,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩]
def toyShift (i : Slot 2 1) : Shift 1 :=
  if i.val = 0 then ⟨1,by decide⟩ else ⟨-1,by decide⟩
def accepts (i : Slot 2 1) : Bool :=
  let z := raw (toyShift i) i
  decide (0 ≤ z ∧ z < 2)

theorem allDraws : draws.Nodup ∧ ∀ i : Slot 2 1, i ∈ draws := by
  constructor
  · decide
  · intro i
    have := i.property
    simp [draws, Subtype.ext_iff]
    omega

theorem maskDependent : draws.countP accepts = 3 ∧
    draws.countP (fun i => decide (i.val < 2)) = 2 := by decide
end BoundaryExample

/- Existence of the uniform sample space. This is a mathematical existence
   argument. Checking these theorems does not enumerate cryptographic inputs. -/
private def Covered (A : Type) := ∃ xs : List A, ∀ a, a ∈ xs

private theorem coverFin (m : Nat) : Covered (Fin m) :=
  ⟨List.ofFn id, fun a => List.mem_ofFn.mpr ⟨a, rfl⟩⟩

private theorem coverSlot (m : Nat) (b : Int) : Covered (Slot m b) := by
  let pack (i : Fin ((m : Int) + 2*b).toNat) : Slot m b := ⟨i.val, by omega⟩
  refine ⟨List.ofFn pack, ?_⟩
  intro a
  have ha := a.property
  apply List.mem_ofFn.mpr
  refine ⟨⟨a.val.toNat, by omega⟩, ?_⟩
  apply Subtype.ext
  simp only [pack]
  omega

private theorem coverPair {A B : Type} (ha : Covered A) (hb : Covered B) :
    Covered (A × B) := by
  obtain ⟨xs, hx⟩ := ha
  obtain ⟨ys, hy⟩ := hb
  refine ⟨xs.flatMap (fun x => ys.map (fun y => (x,y))), ?_⟩
  intro p
  exact List.mem_flatMap.mpr ⟨p.1, hx _, List.mem_map.mpr ⟨p.2, hy _, rfl⟩⟩

private theorem coverVec {A : Type} (m : Nat) (ha : Covered A) :
    Covered (Fin m → A) := by
  obtain ⟨ys, hy⟩ := ha
  induction m with
  | zero =>
    refine ⟨[fun k => Fin.elim0 k], ?_⟩
    intro f
    apply List.mem_singleton.mpr
    funext k
    exact Fin.elim0 k
  | succ m ih =>
    obtain ⟨xs, hx⟩ := ih
    refine ⟨ys.flatMap (fun a => xs.map (fun f => fun k : Fin (m+1) => Fin.cases a f k)), ?_⟩
    intro f
    refine List.mem_flatMap.mpr ⟨f 0, hy _, List.mem_map.mpr ⟨fun i => f i.succ, hx _, ?_⟩⟩
    funext k
    cases k using Fin.cases <;> rfl

private theorem trim {A : Type} (xs : List A) :
    ∃ ys : List A, ys.Nodup ∧ ∀ a, a ∈ xs → a ∈ ys := by
  classical
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨ys, hd, hs⟩ := ih
    by_cases hm : x ∈ ys
    · refine ⟨ys, hd, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with h|h
      · exact h.symm ▸ hm
      · exact hs _ h
    · refine ⟨x :: ys, List.nodup_cons.mpr ⟨hm, hd⟩, ?_⟩
      intro a ha
      exact List.mem_cons.mpr ((List.mem_cons.mp ha).imp_right (hs a))

theorem plansExist (b : Profile) :
    ∃ plans : List (Plan b), plans.Nodup ∧ ∀ p, p ∈ plans := by
  have cover : Covered (Plan b) :=
    coverVec 512 (coverPair (coverVec 48 (coverFin 256))
      (coverVec 1280 (coverSlot (width b) 196)))
  obtain ⟨xs, hx⟩ := cover
  obtain ⟨ys, hd, hy⟩ := trim xs
  exact ⟨ys, hd, fun p => hy p (hx p)⟩

theorem plansNonempty (b : Profile) (plans : List (Plan b)) (all : ∀ p, p ∈ plans) :
    plans ≠ [] := by
  let zero : Plan b := fun _ => (fun _ => 0, fun _ => ⟨0, by omega⟩)
  intro h
  have := all zero
  simp [h] at this

/- A separate test of §5, second change only. Fix the prefix, base oracle
   and future coins. On a forced rejection the reference continuation is
   independent of the rejected draw. Its queries may adapt to previous answers.
   Later signing successes can overwrite entries without consulting the table.
   The final Bool can encode any binary test of the observable transcript. -/
namespace ClassicalStep
variable {X V D : Type} [DecidableEq X]

inductive Future (X V : Type) where
  | finish (result : Bool)
  | ask (x : X) (next : V → Future X V)
  | write (x : X) (v : V) (next : Future X V)

def put (h : X → V) (x : X) (v : V) : X → V :=
  fun y => if y = x then v else h y

def run : Future X V → (X → V) → Nat × Bool
  | .finish b, _ => (0,b)
  | .ask x next, h =>
    let r := run (next (h x)) h
    (r.1 + 1, r.2)
  | .write x v next, h => run next (put h x v)

private theorem countUnion (xs : List D) (p q r : D → Bool)
    (hit : ∀ d, p d = true → q d = true ∨ r d = true) :
    xs.countP p ≤ xs.countP q + xs.countP r := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := hit a
    simp only [List.countP_cons]
    split <;> split <;> split <;> first | omega | grind

/-- B is the largest allowed multiplicity of any hash input in the *original*
    draw list. A changed table can differ from the base only at that input.
    No distributional assumption is made about draws after conditioning on reject. -/
private theorem changedCount (xs : List D) (point : D → X) (reject : D → Bool)
    (B : Nat) (atom : ∀ x, xs.countP (fun d => decide (point d = x)) ≤ B)
    (f : Future X V) (h : X → V) (changed : D → X → V)
    (off : ∀ d y, point d ≠ y → changed d y = h y) :
    xs.countP (fun d => reject d && decide ((run f (changed d)).2 ≠ (run f h).2)) ≤
      (run f h).1 * B := by
  induction f generalizing h changed with
  | finish b => simp [run]
  | write x v next ih =>
    simp only [run]
    apply ih
    intro d y hy
    simp only [put, off d y hy]
  | ask x next ih =>
    simp only [run, Nat.add_mul, Nat.one_mul]
    refine Nat.le_trans (countUnion xs _
      (fun d => reject d && decide ((run (next (h x)) (changed d)).2 ≠
          (run (next (h x)) h).2))
      (fun d => decide (point d = x)) ?_)
      (Nat.add_le_add (ih (h x) h changed off) (atom x))
    intro d hd
    by_cases he : point d = x
    · exact Or.inr (decide_eq_true he)
    · left
      simpa only [Bool.and_eq_true, decide_eq_true_eq, off d x he] using hd

/-- With uniform draws and a nonempty list, division by xs.length gives
    Pr[reject AND different final test] ≤ Q · B / xs.length. Successful
    attempts agree by construction in this comparison. This bound allows
    arbitrary dependence of both rejection and the written seed on the draw. -/
theorem rejectedWrite (xs : List D) (point : D → X) (seed : D → V) (reject : D → Bool)
    (B Q : Nat) (atom : ∀ x, xs.countP (fun d => decide (point d = x)) ≤ B)
    (f : Future X V) (h : X → V) (budget : (run f h).1 ≤ Q) :
    xs.countP (fun d => reject d &&
      decide ((run f (put h (point d) (seed d))).2 ≠ (run f h).2)) ≤ Q * B := by
  refine Nat.le_trans (changedCount xs point reject B atom f h
    (fun d => put h (point d) (seed d)) ?_) (Nat.mul_le_mul_right B budget)
  intro d y hy
  simp [put, Ne.symm hy]
end ClassicalStep

namespace ClassicalStep
variable {X V D : Type} [DecidableEq X]

/- Local first change in §5. Fix the actual draw y and a prefix with a
   particular list of prior reads. On a fresh input, exchanging the unseen
   table entry with the signer's independent seed is a permutation. -/
def exchange (x : X) (p : (X → V) × V) : (X → V) × V :=
  (put p.1 x p.2, p.1 x)

theorem exchange_twice (x : X) (p : (X → V) × V) :
    exchange x (exchange x p) = p := by
  apply Prod.ext
  · funext z
    by_cases h : z = x <;> simp [exchange, put, h]
  · simp [exchange, put]

/-- A prefix indicator must depend only on previously read values.
    The final test sees the selected challenge and the resulting oracle.
    The unused independent seed in the real game is private. -/
theorem freshRead (past : List X) (x : X) (fresh : x ∉ past)
    (consistent : (X → V) → Bool)
    (locality : ∀ h g, (∀ z ∈ past, h z = g z) → consistent h = consistent g)
    (test : V → (X → V) → Bool)
    (xs : List ((X → V) × V)) (once : xs.Nodup) (all : ∀ a, a ∈ xs) :
    xs.countP (fun p => consistent p.1 && test (p.1 x) p.1) =
    xs.countP (fun p => consistent p.1 && test p.2 (put p.1 x p.2)) := by
  let real := fun p : (X → V) × V => consistent p.1 && test (p.1 x) p.1
  let alt := fun p : (X → V) × V => consistent p.1 && test p.2 (put p.1 x p.2)
  have eq : ∀ p, real p = alt (exchange x p) := by
    intro p
    have prior : consistent p.1 = consistent (exchange x p).1 := by
      apply locality
      intro z hz
      have hz' : z ≠ x := fun e => fresh (e ▸ hz)
      simp [exchange, put, hz']
    have twice := congrArg Prod.fst (exchange_twice x p)
    change put (exchange x p).1 x (exchange x p).2 = p.1 at twice
    unfold real alt
    rw [prior, twice]
    rfl
  exact (show xs.countP real = xs.countP alt by
    simpa only [List.countP_map, Function.id_comp] using
      (equalCounts (exchange x) (exchange x) (exchange_twice x)
        (exchange_twice x) real alt eq xs once all id))

theorem priorHit (xs : List D) (point : D → X) (past : List X)
    (B : Nat) (atom : ∀ x, xs.countP (fun d => decide (point d = x)) ≤ B) :
    xs.countP (fun d => decide (point d ∈ past)) ≤ past.length * B := by
  induction past with
  | nil => simp
  | cons x rest ih =>
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    refine Nat.le_trans (countUnion xs _ (fun d => decide (point d ∈ rest))
      (fun d => decide (point d = x)) ?_) (Nat.add_le_add ih (atom x))
    intro d hd
    simp only [decide_eq_true_eq, List.mem_cons] at hd ⊢
    exact hd.symm
end ClassicalStep

/- Audit main statements, including the negative control. -/
#print axioms uniqueSource
#print axioms fixedHash_injective
#print axioms sixCapacity
#print axioms recoverSymbol
#print axioms highStable
#print axioms hintCorrect
#print axioms recoverHigh
#print axioms backward_forward
#print axioms forward_backward
#print axioms attempt
#print axioms oneAttempt_counts
#print axioms capped_counts
#print axioms profiles
#print axioms plansExist
#print axioms plansNonempty
#print axioms BoundaryExample.allDraws
#print axioms BoundaryExample.maskDependent
#print axioms ClassicalStep.freshRead
#print axioms ClassicalStep.priorHit
#print axioms ClassicalStep.rejectedWrite

end LatticePost
