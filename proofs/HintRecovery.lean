import HintModes

/-! A successful finish supplies the hint bytes to the recovery proof.
    No assumption about the provider's subsequent reply is needed. -/
namespace LatticePost.Reference.CSource.HintLoop
open Recovery (Mode layout capacity span Guarantee Buffer)
open Candidate (Vector prepare hintBytes responseBytes)
open Seeded (Bytes)
open Wire.Sparse (packHint unpackHint)
set_option maxRecDepth 4096

theorem frontEq {n : Nat} (xs : Buffer) (size : xs.length = n) :
    List.ofFn (Wire.front n xs) = xs := by
  apply List.ext_getElem
  · simp [size]
  intro i h h'
  simp only [List.getElem_ofFn,Wire.front,List.getElem?_toArray,List.getElem?_eq_getElem h',
    Option.getD_some]

theorem success (m : Mode) (w : Nat) (lo z : Vector m) (r v : Residual m)
    (pass : (finish m w lo z r v).1 = true) :
    let p := params m
    let h := markedBits m r v
    let tail := (finish m w lo z r v).2.drop (responseBytes m)
    responsesOK m w lo z = true ∧
    (finish m w lo z r v).2 = List.ofFn (Candidate.packed m z) ++ tail ∧
    tail.length = hintBytes m ∧ tail = packHint p.cap h ∧ unpackHint p.cap tail = h := by
  dsimp only
  rw [finishEq] at pass ⊢
  split at pass
  · rename_i valid
    have size : (params m).cap + (params m).rows = hintBytes m := by cases m <;> decide
    have small : (params m).cap < 256 := by cases m <;> decide
    have wt := valid.2
    rw [← Wire.Sparse.weight] at wt
    rw [if_pos valid]
    simp only [Wire.afterPrefix]
    exact ⟨(Bool.and_eq_true _ _ |>.mp valid.1).1,True.intro,
      (Wire.Sparse.hintSize _ wt).trans size,True.intro,Wire.Sparse.hintRound _ small wt⟩
  · contradiction

theorem beforeVerification (m : Mode) (i : Wire.ProfileId) (msg : Bytes (capacity m i))
    (pk : Buffer) (len : pk.length = (layout m).publicBytes) (seed : Bytes (layout m).seed)
    (z : Vector m) (r v : Residual m) (raw : ∀ j, -2*8380417 ≤ z j ∧ z j ≤ 2*8380417)
    (pass : (finish m (span m i) (prepare m i msg).2 z r v).1 = true) :
    Guarantee m i pk (List.ofFn seed ++ (finish m (span m i) (prepare m i msg).2 z r v).2) msg := by
  let lo := (prepare m i msg).2
  let suffix := (finish m (span m i) lo z r v).2
  let t : Candidate.Trial m := ⟨z,raw,seed,Wire.front (hintBytes m) (suffix.drop (responseBytes m)),[],true⟩
  obtain ⟨good,complete,size,_⟩ := success m _ _ z r v pass
  have reaches : Candidate.Reaches m i msg t := by
    apply (Candidate.reached _ _ _ _).mpr
    refine ⟨rfl,?_⟩
    simpa only [Candidate.bad,t,List.append_nil,responsesOK,Bool.not_eq_true'] using good
  have eq : Candidate.packet m i msg t = List.ofFn seed ++ suffix := by
    rw [Candidate.unchanged _ _ _ _ reaches]
    change List.ofFn seed ++ (List.ofFn (Candidate.packed m z) ++
      List.ofFn (Wire.front (hintBytes m) (suffix.drop (responseBytes m)))) = _
    rw [frontEq _ size]
    exact congrArg (List.ofFn seed ++ ·) complete.symm
  rw [← eq]
  exact Candidate.beforeVerification m i msg pk len t reaches

#print axioms success
#print axioms beforeVerification
end LatticePost.Reference.CSource.HintLoop
