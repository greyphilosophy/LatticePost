import PolyStage

/-! Compose the nested array updates in execution order. The final per-index scaling
    models the independent coefficient stores of the inverse scaling loop. -/
namespace LatticePost.Reference.CSource.Polynomial
open Transform

abbrev Words := Index → Nat
def words (p : Poly) : Words := fun j => (p j).val

def runStage (back : Bool) (a : Array Nat) (s : Nat × Nat) :=
  (grid (128/s.1) s.1).foldl (fun b k => step back s.1 s.2 k b) a

def execute (back : Bool) (a : Array Nat) :=
  (loop back).foldl (runStage back) a

def forward (x : Words) : Words :=
  let a := execute false (Array.ofFn x)
  fun j => read a j.val

def unscaled (x : Words) : Words :=
  let a := execute true (Array.ofFn x)
  fun j => read a j.val

def inverse (x : Words) : Words := fun j => scale (unscaled x j)

theorem init (p : Poly) : Models (Array.ofFn (words p)) (NTT.buffer p) := by
  refine ⟨Array.size_ofFn,fun i hi => ?_⟩
  rw [read,Array.getElem?_ofFn,dif_pos hi]
  exact congrArg Fin.val (NTT.read p ⟨i,hi⟩).symm

theorem foldPass (back : Bool) (w : Nat) (a : Array Nat) (n : Nat) :
    (List.range n).foldl (fun b k => step back w (cursor back w) k b) a =
      pass back w (cursor back w) a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.foldl_append,ih]; rfl

theorem runStageEq (back : Bool) {w : Nat} (good : w ∈ NTT.stages)
    {a : Array Nat} {p : NTT.Buffer} (h : Models a p) :
    Models (runStage back a (w,cursor back w)) (stage back w p) := by
  simp only [runStage,order good,foldPass]
  exact passEq back good h

def run (back : Bool) (ws : List Nat) (a : Array Nat) :=
  ws.foldl (fun b w => runStage back b (w,cursor back w)) a

theorem executeEq (back : Bool) (a : Array Nat) :
    execute back a = run back (stages back) a := by
  rw [execute,planEq,List.foldl_map]
  rfl

theorem forwardStages (ws : List Nat) (good : ∀ w ∈ ws, w ∈ NTT.stages)
    {a : Array Nat} {p : NTT.Buffer} (h : Models a p) :
    Models (run false ws a) (NTT.run ws p) := by
  induction ws generalizing a p with
  | nil => exact h
  | cons w ws ih =>
    exact ih (fun i hi => good i (List.mem_cons_of_mem _ hi))
      (runStageEq false (good w (by simp)) h)

theorem inverseStages (ws : List Nat) (good : ∀ w ∈ ws, w ∈ NTT.stages)
    {a : Array Nat} {p : NTT.Buffer} (h : Models a p) :
    Models (run true ws.reverse a) (NTT.undo ws p) := by
  induction ws with
  | nil => exact h
  | cons w ws ih =>
    rw [run,List.reverse_cons,List.foldl_append,NTT.undo]
    exact runStageEq true (good w (by simp)) (ih (fun i hi => good i (List.mem_cons_of_mem _ hi)))

theorem forwardEq (p : Poly) : forward (words p) = words (NTT.ntt p) := by
  funext j
  rw [forward,executeEq]
  exact (forwardStages NTT.stages (fun _ h => h) (init p)).2 _ j.isLt

def beforeScale (p : Poly) : Poly := fun j => NTT.undo NTT.stages (NTT.buffer p) j.val

theorem unscaledEq (p : Poly) : unscaled (words p) = words (beforeScale p) := by
  funext j
  rw [unscaled,executeEq]
  exact (inverseStages NTT.stages (fun _ h => h) (init p)).2 _ j.isLt

theorem normalized (p : Poly) :
    (fun j => scale (words p j)) = words (fun j => p j * 8347681) := by
  unfold words
  funext j
  rw [scaleEq]

theorem scaled (p : Poly) : (fun j => beforeScale p j * 8347681) = NTT.inv p := by
  unfold NTT.inv beforeScale
  rfl

theorem inverseEq (p : Poly) : inverse (words p) = words (NTT.inv p) := by
  unfold inverse
  rw [unscaledEq,normalized,scaled]

theorem roundTrip (p : Poly) : inverse (forward (words p)) = words p := by
  rw [forwardEq,inverseEq,NTT.undoNTT]

#print axioms forwardEq
#print axioms inverseEq
#print axioms roundTrip
end LatticePost.Reference.CSource.Polynomial
