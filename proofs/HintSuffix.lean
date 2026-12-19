import HintProgram
import WriterModes

/-! Run the actual response stores, residual checks and sparse stores in
    one suffix. The last mask covers both regions on either outcome. -/
namespace LatticePost.Reference.CSource.HintLoop
open Writer (Memory)
open Recovery (Mode layout)
open Candidate (Vector)
open Stream (Byte)

def params : Mode → Layout
  | .small => layout44
  | .large => layout65

def evaluate : Mode → Int → Int → Nat × Bool × Bool
  | .small => evaluate44
  | .large => evaluate65

abbrev Residual (m : Mode) := Fin ((params m).rows*256) → Int

def startBuffer (m : Mode) (z : Vector m) :=
  (Writer.execute 0 (layout m).bits (fun i => Candidate.field m (z i)) 0 (fun _ => 0)).1

theorem initial (m : Mode) (z : Vector m) :
    Writer.cleared (params m).start ((params m).cap+(params m).rows) (startBuffer m z) ∧
    List.ofFn (Writer.slice 0 (params m).start (startBuffer m z)) =
      List.ofFn (Candidate.packed m z) := by
  have ok : Reference.Bits.supported (layout m).bits := by
    cases m <;> unfold Reference.Bits.supported <;> decide
  have size : 8*(params m).start < 2^32 := by cases m <;> decide
  have fit : (0+(layout m).count)*(layout m).bits ≤ 8*(params m).start := by cases m <;> decide
  have small : (layout m).count*(layout m).bits < 2^32 := by cases m <;> decide
  constructor
  · intro j
    exact (Writer.access ok fit size 0 (fun i => Candidate.field m (z i)) (fun _ => 0)
      ((params m).start+j.val)).2 (Or.inr (by omega))
  · rw [startBuffer,Writer.encode ok small _ _ _ _ (fun _ => rfl)]
    cases m <;> rfl

def output (p : Layout) (h : Wire.Sparse.Bits p.rows) (a : Memory) (other : Bool) :=
  let s := run p h a (p.rows*256)
  let ok := other && !s.bad
  (ok,(List.ofFn (Writer.slice 0 p.start s.data) ++ bytes p s).map (Candidate.masked ok))

theorem maskList (b : Bool) (xs : List Byte) :
    xs.map (Candidate.masked b) = if b then xs else List.replicate xs.length 0 := by
  induction xs with
  | nil => cases b <;> rfl
  | cons x xs ih => cases b <;> simp_all [Candidate.maskEq,List.replicate_succ]

theorem outputEq {p : Layout} (ok : p.valid) (h : Wire.Sparse.Bits p.rows)
    (a : Memory) (zero : Writer.cleared p.start (p.cap+p.rows) a) (other : Bool) :
    output p h a other =
      if other = true ∧ (PointMass.digits (p.rows*256)).xs.countP h ≤ p.cap then
        (true,List.ofFn (Writer.slice 0 p.start a) ++ Wire.Sparse.packHint p.cap h)
      else (false,List.replicate (p.start+(p.cap+p.rows)) 0) := by
  obtain ⟨bad,data,fr⟩ := finalEq ok h a zero
  have unchanged : Writer.slice 0 p.start (run p h a (p.rows*256)).data =
      Writer.slice 0 p.start a := by
    funext j
    exact fr _ (Or.inl (by omega))
  have fit := Nat.le_of_lt ok.2
  simp only [output,maskList,unchanged,bad,data]
  rw [← HintScan.keep]
  by_cases pass : HintScan.keep p.cap h other = true
  · obtain ⟨good,weight⟩ := (HintScan.keepIff _ _ _ fit).mp pass
    rw [if_pos pass,if_pos ⟨good,weight⟩,pass,HintScan.canonical _ _ fit weight]
  · have fail := mt (HintScan.keepIff p.cap h other fit).mpr pass
    rw [if_neg fail,if_neg pass,Bool.eq_false_iff.mpr pass]
    simp [HintScan.bytes,HintScan.slots]

def markedBits (m : Mode) (r v : Residual m) : Wire.Sparse.Bits (params m).rows :=
  fun i => decide ((evaluate m (r i) (v i)).1 ≠ 0)

def responsesOK (m : Mode) (w : Nat) (lo z : Vector m) :=
  !(Candidate.accumulate false (Candidate.failures m lo z w))

def residualsOK (m : Mode) (r v : Residual m) :=
  (List.ofFn (fun j => evaluate m (r j) (v j))).all accepted

def finish (m : Mode) (w : Nat) (lo z : Vector m) (r v : Residual m) :=
  output (params m) (markedBits m r v) (startBuffer m z)
    (responsesOK m w lo z && residualsOK m r v)

theorem finishEq (m : Mode) (w : Nat) (lo z : Vector m) (r v : Residual m) :
    let p := params m
    let h := markedBits m r v
    finish m w lo z r v =
      if (responsesOK m w lo z && residualsOK m r v) = true ∧
          (PointMass.digits (p.rows*256)).xs.countP h ≤ p.cap then
        (true,List.ofFn (Candidate.packed m z) ++ Wire.Sparse.packHint p.cap h)
      else (false,List.replicate (p.start+(p.cap+p.rows)) 0) := by
  have ok : (params m).valid := by cases m; exact layouts.1; exact layouts.2
  dsimp only
  rw [finish,outputEq ok _ _ (initial m z).1,(initial m z).2]

#print axioms initial
#print axioms outputEq
#print axioms finishEq
end LatticePost.Reference.CSource.HintLoop
