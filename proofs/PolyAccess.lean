import PolyTransform

/-! Instrument the in-place stages, keeping one root in a local for each
    block. Events distinguish the two arrays and record logical indices
    in source order. They do not model instruction latency. -/
namespace LatticePost.Reference.CSource.Polynomial.Access
open Transform

inductive Event where
  | root (i : Nat)
  | load (i : Nat)
  | store (i : Nat)
  deriving DecidableEq

structure State where
  data : Array Nat
  saved : Nat
  log : List Event

def load (back : Bool) (w m k saved : Nat) : Nat × List Event :=
  if k%w = 0 then
    let i := slot back w m k
    (read rootTable i,[.root i])
  else (saved,[])

def visit (back : Bool) (w m k : Nat) (s : State) : State :=
  let t := load back w m k s.saved
  let l := pos w k
  let r := l+w
  let f := if back then inversePair else forwardPair
  let v := f t.1 (read s.data l) (read s.data r)
  ⟨(s.data.setIfInBounds l v.1).setIfInBounds r v.2,t.1,
   s.log ++ (t.2 ++ [.load l,.load r,.store l,.store r])⟩

def scan (back : Bool) (w m : Nat) (a : Array Nat) : Nat → State
  | 0 => ⟨a,0,[]⟩
  | k+1 => visit back w m k (scan back w m a k)

def events (back : Bool) (w m k : Nat) : List Event :=
  let l := pos w k
  (if k%w = 0 then [Event.root (slot back w m k)] else []) ++
    [.load l,.load (l+w),.store l,.store (l+w)]

def savedAt (back : Bool) (w m n : Nat) :=
  if n = 0 then 0 else read rootTable (slot back w m (n-1))

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem sameBlock : ∀ d : Fin 8, ∀ k : Fin 128, let w := 2^d.val
    k.val % w ≠ 0 → k.val ≠ 0 ∧ (k.val-1)/w = k.val/w := by decide +kernel

theorem loadEq (back : Bool) {w : Nat} (good : w ∈ NTT.stages) (m k : Nat) (lt : k < 128) :
    load back w m k (savedAt back w m k) =
      (read rootTable (slot back w m k),if k%w = 0 then [.root (slot back w m k)] else []) := by
  by_cases b : k%w = 0
  · simp only [load,if_pos b]
  obtain ⟨d,rfl⟩ := NTT.valid good
  obtain ⟨nz,eq⟩ := sameBlock d ⟨k,lt⟩ b
  dsimp only at nz eq
  simp only [load,if_neg b,savedAt,if_neg nz,slot,eq]

theorem scanEq (back : Bool) {w : Nat} (good : w ∈ NTT.stages) (m : Nat) (a : Array Nat)
    (n : Nat) (le : n ≤ 128) :
    scan back w m a n =
    ⟨pass back w m a n,savedAt back w m n,(List.range n).flatMap (events back w m)⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [scan,ih (by omega),List.range_succ,List.flatMap_append,List.flatMap_singleton,pass]
    simp only [visit,loadEq back good m k le]
    cases back <;> rfl

def schedule (back : Bool) (w : Nat) :=
  (List.range 128).flatMap (events back w (cursor back w))

def instrument (back : Bool) : List (Nat × Nat) → Array Nat → Array Nat × List Event
  | [], a => (a,[])
  | (w,m)::ws, a =>
    let s := scan back w m a 128
    let rest := instrument back ws s.data
    (rest.1,s.log ++ rest.2)

theorem instrumentEq (back : Bool) (ws : List Nat) (good : ∀ w ∈ ws, w ∈ NTT.stages)
    (a : Array Nat) :
    instrument back (ws.map (fun w => (w,cursor back w))) a =
      (run back ws a,ws.flatMap (schedule back)) := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    have h := good w (by simp)
    simp only [List.map_cons,instrument,scanEq back h _ _ 128 (by decide),
      ih (fun i hi => good i (List.mem_cons_of_mem _ hi)),List.flatMap_cons,run,
      List.foldl_cons,runStage,order h,foldPass,schedule]

theorem traceEq (back : Bool) (a : Array Nat) :
    instrument back (loop back) a =
      (execute back a,(stages back).flatMap (schedule back)) := by
  rw [executeEq,planEq]
  apply instrumentEq
  cases back <;> simp [stages]

theorem paired (back : Bool) (a b : Array Nat) :
    (instrument back (loop back) a).2 = (instrument back (loop back) b).2 := by
  rw [traceEq,traceEq]

/-- Include the inverse's final sequential read and write at each index. -/
def trace (back : Bool) (a : Array Nat) :=
  (instrument back (loop back) a).2 ++
    (if back then (List.range 256).flatMap (fun i => [Event.load i,.store i]) else [])

theorem independent (back : Bool) (a b : Array Nat) : trace back a = trace back b := by
  unfold trace
  rw [paired back a b]

theorem counts (back : Bool) (a : Array Nat) :
    (trace back a).length = if back then 4863 else 4351 := by
  rw [trace,traceEq]
  dsimp only
  cases back <;> decide +kernel

#print axioms traceEq
#print axioms independent
#print axioms counts
end LatticePost.Reference.CSource.Polynomial.Access
