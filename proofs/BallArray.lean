import BallWrites

/-! Whole-array agreement on the two complete scans in SampleInBall.
    Includes partial state on a short read. -/
namespace LatticePost.Reference.BallArray
open ScanBits ScanArray
open BallWrites (Raw)
open Transform (Poly)
open Stream (Byte)
set_option maxHeartbeats 1300000

abbrev State := Nat × Array Nat

def write (prev sign i j : Nat) (active : Bool) (a : Array Nat) (k : Nat) :=
  let v := select (get a k) prev (active && (i == k))
  a.setIfInBounds k (select v sign (active && (j == k)))

theorem writeEq (prev sign i j : Nat) (active : Bool) (f : Buffer) (k : Nat) :
    write prev sign i j active (tab 256 f) k =
      tab 256 (BallWrites.store prev sign i j active f k) :=
  by
    have h := ScanArray.store 256 f k (BallWrites.change prev sign i j active k)
    refine h.trans (congrArg (tab 256) ?_)
    funext pos
    by_cases eq : k = pos <;> simp [BallWrites.store,eq]

theorem oldEq (f : Buffer) (j : Nat) :
    BallWrites.old (get (tab 256 f)) j = BallWrites.old f j := by
  unfold BallWrites.old
  have h (xs : List Nat) (bound : ∀ x ∈ xs, x < 256) (v : Nat) :
      run xs j true (get (tab 256 f)) v = run xs j true f v := by
    induction xs generalizing v with
    | nil => simp [run]
    | cons x xs ih =>
      rw [run,run,List.foldl_cons,List.foldl_cons,getTab f (bound x (by simp))]
      exact ih (fun t ht => bound t (List.mem_cons_of_mem _ ht)) _
  exact h _ (fun _ e => List.mem_range.mp e) _

def next (tau n : Nat) (s : Stream.Tape) (st : State) (j : Byte) : State :=
  let i := n+st.1
  let active := decide (st.1 < tau) && decide (j.val ≤ i)
  let sign := SignBuffer.coefficient s st.1
  let v := BallWrites.old (get st.2) j.val
  (st.1+flag active,(List.range 256).foldl (write v sign i j.val active) st.2)

theorem nextEq (tau n : Nat) (s : Stream.Tape) (st : Raw) (j : Byte) :
    next tau n s (BallWrites.tab st) j = BallWrites.tab (BallWrites.next tau n s st j) := by
  simp only [next,BallWrites.tab,BallWrites.next,oldEq]
  rw [List.foldl_hom (tab 256) (writeEq _ _ _ _ _)]

def pack (st : Ball.State) := BallWrites.tab (BallWrites.view st)

theorem loop {tau n : Nat} (room : n+tau = 256) (top : tau < 64)
    (s : Stream.Tape) (sign : Nat → Bool) (same : ∀ k, k < 64 → Stream.sign s k = sign k)
    (js : List Byte) (st : Ball.State) (ok : st.1 ≤ tau) :
    js.foldl (next tau n s) (pack st) =
      pack (js.foldl (Ball.step tau n sign) st) := by
  induction js generalizing st with
  | nil => rfl
  | cons j js ih =>
    have step : Ball.step tau n (Stream.sign s) st j = Ball.step tau n sign st j := by
      simp only [Ball.step,same _ (Nat.lt_of_le_of_lt ok top)]
    have bound : (Ball.step tau n sign st j).1 ≤ tau := by
      unfold Ball.step; split <;> (try dsimp only) <;> omega
    rw [List.foldl_cons,List.foldl_cons,pack,nextEq,BallWrites.nextEq room top s st ok,step]
    exact ih _ bound

def scan (tau n : Nat) (s : Stream.Tape) : State :=
  (Stream.indices s 248).foldl (next tau n s) (0,Array.replicate 256 0)

theorem scanEq {tau n : Nat} (room : n+tau = 256) (top : tau < 64)
    (s : Stream.Tape) (sign : Nat → Bool) (same : ∀ k, k < 64 → Stream.sign s k = sign k) :
    scan tau n s = pack ((Stream.indices s 248).foldl
      (Ball.step tau n sign) (Ball.view [])) := by
  have e : (0,Array.replicate 256 0) = pack (Ball.view []) := by
    rw [← ScanArray.start]; rfl
  rw [scan,e,loop room top s sign same _ _ (Nat.zero_le _)]

def decode (a : Array Nat) : Poly := fun k => Fin.ofNat 8380417 (get a k.val)
def sample (tau n : Nat) (s : Stream.Tape) : Option Poly :=
  let st := scan tau n s
  if st.1 = tau then some (decode st.2) else none

theorem sampleEq {tau n : Nat} (room : n+tau = 256) (top : tau < 64)
    (s : Stream.Tape) (sign : Nat → Bool) (same : ∀ k, k < 64 → Stream.sign s k = sign k) :
    sample tau n s =
      let st := (Stream.indices s 248).foldl (Ball.step tau n sign) (Ball.view [])
      if st.1 = tau then some st.2 else none := by
  have e (p : Poly) : decode (tab 256 (BallWrites.encode p)) = p := by
    funext i
    rw [decode,getTab _ i.isLt,BallWrites.enc]
    exact Fin.ext (Nat.mod_eq_of_lt (p i).isLt)
  simp only [sample,scanEq room top s sign same,pack,BallWrites.tab,BallWrites.view,e]

theorem mode44 (s : Stream.Tape) :
    sample 39 217 s =
      (Sign44.expand (Stream.first 8 s) (fun i => s (8+i.val))).map
        (fun c => Ball.coeff c.val) := by
  have h := (Ball.trace (tau := 39) (n := 217) rfl (Sign44.sign (Stream.first 8 s))
    (Stream.indices s 248) [] (by simp [Ball.safe])).2
  rw [sampleEq rfl (by decide) _ _ (SignBuffer.firstEight s),← h,
    Sign44.expand,Ball.insert44]
  unfold Stream.indices
  generalize (List.ofFn _).foldl _ [] = xs
  dsimp only [Ball.view]
  split <;> rfl

theorem mode65 (s : Stream.Tape) :
    sample 49 207 s =
      let st := Ball.view (Stream.sample s 248)
      if st.1 = 49 then some st.2 else none := by
  rw [sampleEq rfl (by decide) s (Stream.sign s) (fun _ _ => rfl),← (Ball.challenge65 s 248).2]

#print axioms scanEq
#print axioms sampleEq
#print axioms mode44
#print axioms mode65
end LatticePost.Reference.BallArray
