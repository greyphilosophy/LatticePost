import HintProgram

/-! Ordered output-byte operations of the hint loop. A slot event is a
    read followed by an OR-store. An endpoint event is an assignment. -/
namespace LatticePost.Reference.CSource.HintLoop
open Writer (Memory)
open Wire.Sparse (Bits marked)

inductive Event where
  | update (k : Nat)
  | assign (k : Nat)

def Event.address : Event → Nat
  | .update k | .assign k => k

def visit (p : Layout) (i w : Nat) (bit : Bool) :=
  let w' := advance w bit.toNat
  ((ops p i w bit p.cap).map Prod.fst).map Event.update ++
    [Event.assign (endpoint p.start p.cap i w').1]

def schedule (p : Layout) (i : Nat) :=
  ((List.range p.cap).map (p.start+·)).map Event.update ++
    [Event.assign (p.start+p.cap+i/256)]

def trace (p : Layout) (h : Bits p.rows) (a : Memory) (n : Nat) :=
  (List.range n).flatMap fun i => visit p i (run p h a i).weight (marked h i)

theorem traceEq {p : Layout} (ok : p.valid) (h : Bits p.rows) (a : Memory) :
    trace p h a (p.rows*256) = (List.range (p.rows*256)).flatMap (schedule p) := by
  unfold trace
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  simp only [visit,order ok,endEq ok (List.mem_range.mp hi),schedule]

theorem paired {p : Layout} (ok : p.valid) (h g : Bits p.rows) (a b : Memory) :
    trace p h a (p.rows*256) = trace p g b (p.rows*256) := by
  rw [traceEq ok,traceEq ok]

theorem visitCount (p : Layout) (n : Nat) :
    ((List.range n).flatMap (schedule p)).length = n*(p.cap+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih,Nat.succ_mul]
    simp [schedule]

theorem bounded {p : Layout} (ok : p.valid) (h : Bits p.rows) (a : Memory) :
    (trace p h a (p.rows*256)).length = p.rows*256*(p.cap+1) ∧
    ∀ e ∈ trace p h a (p.rows*256), p.start ≤ e.address ∧ e.address < p.start+p.cap+p.rows := by
  rw [traceEq ok]
  refine ⟨visitCount _ _,?_⟩
  intro e he
  obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp he
  have := List.mem_range.mp hi
  simp only [schedule,List.mem_append,List.mem_map,List.mem_range,List.mem_singleton] at mem
  rcases mem with ⟨_,⟨j,hj,rfl⟩,rfl⟩|rfl <;> simp only [Event.address] <;> omega

#print axioms traceEq
#print axioms paired
#print axioms bounded
end LatticePost.Reference.CSource.HintLoop
