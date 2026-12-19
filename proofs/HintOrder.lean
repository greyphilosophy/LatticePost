import HintChecks

/-! Restore the exact order of the three failure flags per coefficient.
    Scan every flag even if an earlier test already rejected the suffix. -/
namespace LatticePost.Reference.CSource.HintLoop
open Recovery (Mode)
open Candidate (Vector)
open Writer (Memory)

theorem noExcess (p : Layout) (h : Wire.Sparse.Bits p.rows) (a : Memory) (n : Nat) :
    (run p h a n).bad = false ↔
    ∀ i < n, excess (run p h a (i+1)).weight p.cap = false := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have eq : (run p h a (n+1)).bad = ((run p h a n).bad ||
        excess (run p h a (n+1)).weight p.cap) := rfl
    rw [eq,Bool.or_eq_false_iff,ih]
    constructor
    · rintro ⟨earlier,last⟩ j hj
      by_cases e : j = n
      · exact e.symm ▸ last
      · exact earlier j (by omega)
    · exact fun all => ⟨fun j hj => all j (by omega),all n (by omega)⟩

def orderedFlags (m : Mode) (w : Nat) (lo z : Vector m) (r v : Residual m) :=
  let p := params m
  let h := markedBits m r v
  let a := startBuffer m z
  Candidate.failures m lo z w ++ (List.ofFn fun i : Fin (p.rows*256) =>
    let ev := evaluate m (r i) (v i)
    [ev.2.1,ev.2.2,excess (run p h a (i.val+1)).weight p.cap]).flatten

theorem sourceOrder (m : Mode) (w : Nat) (lo z : Vector m) (r v : Residual m) :
    (finish m w lo z r v).1 =
    !(Candidate.accumulate false (orderedFlags m w lo z r v)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [finish,output,Bool.and_eq_true,responsesOK,residualChecks,accepted,
    Bool.not_eq_true',Bool.or_eq_false_iff,noExcess,Candidate.noFailure,orderedFlags,true_and]
  let p := params m
  let h := markedBits m r v
  let a := startBuffer m z
  let flags := Candidate.failures m lo z w
  let group := fun i : Fin (p.rows*256) =>
    let ev := evaluate m (r i) (v i)
    [ev.2.1,ev.2.2,excess (run p h a (i.val+1)).weight p.cap]
  constructor
  · rintro ⟨⟨first,checks⟩,counts⟩ flag mem
    rcases List.mem_append.mp mem with before | after
    · exact first flag before
    obtain ⟨xs,seen,member⟩ := List.mem_flatten.mp after
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact (checks i).1
    · exact (checks i).2
    · exact counts i.val i.isLt
  · intro all
    have selected (i : Fin (p.rows*256)) (b : Bool) (hb : b ∈ group i) : b = false := by
      apply all
      exact List.mem_append_right flags (List.mem_flatten.mpr
        ⟨group i,List.mem_ofFn.mpr ⟨i,rfl⟩,hb⟩)
    refine ⟨⟨fun b hb => all b (List.mem_append_left _ hb),?_⟩,?_⟩
    · intro i
      exact ⟨selected i _ (by simp [group]),selected i _ (by simp [group])⟩
    · intro i hi
      exact selected ⟨i,hi⟩ _ (by simp [group,h,a,p])

#print axioms noExcess
#print axioms sourceOrder
end LatticePost.Reference.CSource.HintLoop
