import RefineResponse

/-! The byte effects of finish_trial, including its initial clear and its
    final mask. Input vectors are supplied as values. Their signed-word
    reads and the visits counters belong to different typed chunks. -/
namespace LatticePost.Reference.CSource.Refine
open Typed
open Recovery (Mode layout)
open HintLoop (params Residual)
open Candidate (Vector)
set_option maxHeartbeats 1800000

def suffixOps (m : Mode) (q : Addr) (a u : Chunk) (z : Vector m)
    (h : Wire.Sparse.Bits (params m).rows) (other : Bool) :=
  let init := zeroStores q (suffixSize (params m))
  let start := replay u a init
  let first := packPart m z q start
  let ready := replay u start first
  init ++ (first ++ tailBytes (params m) q h ready other)

variable {t : Alloc} {q : Addr} {a u : Chunk}

theorem suffixSafe (m : Mode) (z : Vector m) (h : Wire.Sparse.Bits (params m).rows)
    (other : Bool) (typed : is_uint8_chunk a) (clean : is_uint8_chunk u)
    (live : valid_rw t q (suffixSize (params m))) :
    let ops := suffixOps m q a u z h other
    let last := replay u a ops
    Safe t u a ops ∧ Frame a last q (suffixSize (params m)) ∧
      read last q (suffixSize (params m)) =
        (HintLoop.output (params m) h (HintLoop.startBuffer m z) other).2 := by
  let p := params m
  let init := zeroStores q (suffixSize p)
  let start := replay u a init
  let first := packPart m z q start
  let ready := replay u start first
  have startTyped : is_uint8_chunk start := replayTyped clean typed init
  have readyTyped : is_uint8_chunk ready := replayTyped clean startTyped first
  obtain ⟨s0,fr0⟩ := storesClear live u a
  have zero : Writer.cleared 0 (suffixSize p) (line start q) := by
    intro j
    have atJ : start (shift q j.val) = 0 := fr0.zero j.val (by omega) (Int.ofNat_lt.mpr j.isLt)
    simp only [line,byte,Nat.zero_add,atJ]
    rfl
  obtain ⟨s1,fr1,clear,same⟩ := partSafe m z startTyped clean live zero
  have valid := (shape m).1
  obtain ⟨s2,fr2,out⟩ := tailSafe valid readyTyped clean live h other
  have eq : HintLoop.output p h (line ready q) other =
      HintLoop.output p h (HintLoop.startBuffer m z) other := by
    rw [HintLoop.outputEq valid _ _ clear,HintLoop.outputEq valid _ _ (HintLoop.initial m z).1]
    exact congrArg (fun v => if other = true ∧
      (PointMass.digits (p.rows*256)).xs.countP h ≤ p.cap then
      (true,List.ofFn v ++ Wire.Sparse.packHint p.cap h)
      else (false,List.replicate (p.start+(p.cap+p.rows)) 0)) same
  simp only [suffixOps,safeAppend,replayAppend]
  exact ⟨⟨s0,s1,s2⟩,transFrame fr0.frame (transFrame fr1 fr2),out.trans (congrArg Prod.snd eq)⟩

def finishing (m : Mode) (work : Addr) (a u : Chunk) (width : Nat)
    (lo z : Vector m) (r v : Residual m) :=
  let q := shift (atField m work .work_sig) (layout m).seed
  suffixOps m q a u z (HintLoop.markedBits m r v)
    (HintLoop.responsesOK m width lo z && HintLoop.residualsOK m r v)

theorem finishPrefixes (m : Mode) {work : Addr} (width : Nat) (lo z : Vector m) (r v : Residual m)
    (typed : is_uint8_chunk a) (clean : is_uint8_chunk u)
    (live : valid_rw t work (workCells m)) :
    let ops := finishing m work a u width lo z r v
    let base := atField m work .work_sig
    let q := shift base (layout m).seed
    let n := suffixSize (params m)
    Prefixes t u a ops ∧ ∀ b, Runs t u a ops b →
      Frame a b q n ∧ read b base (layout m).seed = read a base (layout m).seed ∧
      read b q n = (HintLoop.finish m width lo z r v).2 := by
  obtain ⟨ok,fr,out⟩ := suffixSafe m z (HintLoop.markedBits m r v)
    (HintLoop.responsesOK m width lo z && HintLoop.residualsOK m r v)
    typed clean (suffixLive m live)
  refine ⟨prefixEq typed clean ok,?_⟩
  intro b run
  rw [((runsEq typed clean).mp run).2]
  exact ⟨fr,fr.preserve (adjacent _ _ _),out⟩

#print axioms suffixSafe
#print axioms finishPrefixes
end LatticePost.Reference.CSource.Refine
