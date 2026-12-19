import RefineHints

/-! The last pass reads and masks every suffix byte on either outcome.
    A rejected suffix has all its response, slot and endpoint bytes zero. -/
namespace LatticePost.Reference.CSource.Refine
open Typed
open Recovery (Buffer)
open HintLoop (Layout)
set_option maxHeartbeats 1600000

def maskOps (keep : Bool) : Addr → Buffer → Log
  | _,[] => []
  | q,x::xs => pair q x (Candidate.masked keep x) ++ maskOps keep (shift q 1) xs

variable {t : Alloc} {q : Addr} {a u : Chunk} {n : Nat} {p : Layout}

theorem readCons (a : Chunk) (q : Addr) (n : Nat) :
    read a q (n+1) = byte a q :: read a (shift q 1) n := by
  rw [Nat.add_comm,splitRead]
  simp [Typed.read,List.ofFn_succ,view,line]

theorem maskSafe (u : Chunk) (keep : Bool) (typed : is_uint8_chunk a) (live : valid_rw t q n) :
    let xs := read a q n
    let ops := maskOps keep q xs
    let last := replay u a ops
    Safe t u a ops ∧ Frame a last q n ∧ read last q n = xs.map (Candidate.masked keep) := by
  induction n generalizing a q with
  | zero => exact ⟨trivial,reflFrame _ _ _,rfl⟩
  | succ n ih =>
    let v := Candidate.masked keep (byte a q)
    let next := write a q [v]
    let r := shift q 1
    let last := replay u next (maskOps keep r (read next r n))
    have hd := startRange live (k := 1) (by omega)
    have fr : Frame a next q 1 := singleFrame a q v
    have same := fr.preserve (flip (headSep q n))
    obtain ⟨ok,frame,out⟩ := ih (a := next) (q := r) (writeTyped typed _ _)
      (subrange live 1 n (by omega)).2.1
    have post : Frame a last q (n+1) :=
      transFrame (prefixFrame fr (by omega)) (subFrame (j := 1) frame (by omega))
    have head : byte last q = v := by
      have atQ : last q = next q := frameIff.mp frame q (headSep q n)
      rw [byte,atQ,show next q = v.val from atStore a q v,Int.toNat_natCast]
      exact Fin.ext (Nat.mod_eq_of_lt v.isLt)
    dsimp only
    rw [readCons,maskOps,← same]
    refine ⟨⟨⟨hd.2,(exactByte typed q).symm⟩,hd.1,ok⟩,post,?_⟩
    change read last q (n+1) = (byte a q :: read next r n).map (Candidate.masked keep)
    rw [readCons,head]
    exact congrArg (List.cons v) out

theorem sliceRead (a : Chunk) (q : Addr) (off len : Nat) :
    read a (shift q off) len = List.ofFn (Writer.slice off len (line a q)) := by
  unfold Typed.read
  congr 1
  funext j
  simp only [view,Writer.slice,line,shiftShift,Int.natCast_add]

theorem parts (a : Chunk) (q : Addr) (p : Layout) (s : HintLoop.Result)
    (mem : line a q = s.data) :
    read a q (suffixSize p) = List.ofFn (Writer.slice 0 p.start s.data) ++ HintLoop.bytes p s := by
  have first := sliceRead a q 0 p.start
  simp only [Int.natCast_zero,shiftZero] at first
  rw [suffixSize,splitRead,splitRead a _ p.cap p.rows,first,shiftShift,← Int.natCast_add,
    sliceRead,sliceRead,mem]
  rfl

def tailBytes (p : Layout) (q : Addr) (h : Wire.Sparse.Bits p.rows) (a : Chunk)
    (other : Bool) : Log :=
  let s := HintLoop.run p h (line a q) (p.rows*256)
  hintOps p q h (line a q) (p.rows*256) ++ maskOps (other && !s.bad) q
    (List.ofFn (Writer.slice 0 p.start s.data) ++ HintLoop.bytes p s)

theorem tailSafe (valid : p.valid) (typed : is_uint8_chunk a) (clean : is_uint8_chunk u)
    (live : valid_rw t q (suffixSize p)) (h : Wire.Sparse.Bits p.rows) (other : Bool) :
    let ops := tailBytes p q h a other
    let last := replay u a ops
    Safe t u a ops ∧ Frame a last q (suffixSize p) ∧
      read last q (suffixSize p) = (HintLoop.output p h (line a q) other).2 := by
  obtain ⟨safe,fr,mem⟩ := hintsSafe valid typed clean live h _ (Nat.le_refl _)
  have raw := parts _ q p _ mem
  let s := HintLoop.run p h (line a q) (p.rows*256)
  have final := maskSafe u (other && !s.bad) (replayTyped clean typed
    (hintOps p q h (line a q) (p.rows*256))) live
  rw [raw] at final
  simp only [tailBytes,replayAppend,safeAppend]
  exact ⟨⟨safe,final.1⟩,transFrame fr final.2.1,final.2.2⟩

#print axioms maskSafe
#print axioms parts
#print axioms tailSafe
end LatticePost.Reference.CSource.Refine
