import RefinePass

/-! The descending C loop. Each reached field is read before its guard.
    Overflow is checked *after* the final store. Failed scans retain the
    entire executed prefix and perform no speculative accesses. -/
namespace LatticePost.Reference.CSource.Refine
open Typed Recovery
open Seeded (Bytes)
set_option maxHeartbeats 1300000

variable {b n : Nat} {p : Addr} {a u : Chunk} {t : Alloc}

def roundOps (k w : Nat) (p : Addr) (z : Int) (xs : Bytes b) : Log :=
  if reject (magnitude z) k w then []
  else pass k p xs (firstCarry z (magnitude z) k w)

def Matches (a : Chunk) (p : Addr) (r : Result b) : Prop :=
  ∀ xs, r.1 = some xs → view a p b = xs

theorem roundSafe (k w : Nat) (z : Int) (u : Chunk) (typed : is_uint8_chunk a)
    (live : valid_rw t p b) :
    let xs := view a p b
    let ops := roundOps k w p z xs
    let last := replay u a ops
    Safe t u a ops ∧ Frame a last p b ∧ Matches last p (Recovery.step k w z xs) := by
  simp only [roundOps,Matches,Recovery.step]
  split
  · exact ⟨trivial,reflFrame a p b,by simp⟩
  · obtain ⟨ok,fr,out⟩ := passSafe k (firstCarry z (magnitude z) k w) u typed live
    refine ⟨ok,fr,?_⟩
    intro xs eq
    split at eq
    · exact out.trans (Option.some.inj eq)
    · contradiction

/-- Materialize a successful result before the next pass. This prevents
    the evaluator from retaining a chain of nested function lookups. -/
def cache (xs : Bytes b) : Bytes b :=
  let data := Array.ofFn xs
  fun i => data[i.val]?.getD 0

theorem cacheEq (xs : Bytes b) : cache xs = xs := by
  funext i
  simp [cache]

structure Plan (b : Nat) where
  result : Result b
  rows : List Log

def Plan.log (x : Plan b) := x.rows.reverse.flatten

def advance (k w : Nat) (p : Addr) (z : Int) (reads : Log) (prev : Plan b) : Plan b :=
  match prev.result.1 with
  | none => prev
  | some xs =>
    let r := Recovery.step k w z xs
    ⟨(r.1.map cache,prev.result.2 ++ r.2),(reads ++ roundOps k w p z xs) :: prev.rows⟩

def walk (b k w : Nat) (p : Addr) :
    {n : Nat} → (Fin n → Int) → (Fin n → Log) → Plan b
  | 0,_,_ => ⟨(some (fun _ => 0),[]),[]⟩
  | _+1,z,f => advance k w p (z 0) (f 0) (walk b k w p (fun j => z j.succ) (fun j => f j.succ))

theorem walkResult (b k w : Nat) (p : Addr) (z : Fin n → Int) (f : Fin n → Log) :
    (walk b k w p z f).result = Recovery.scan b k w z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,Recovery.scan]
    simp only [advance,ih]
    split
    · rename_i h
      rw [ih,h]
      exact Prod.ext h rfl
    · rename_i xs hx
      rw [hx]
      cases eq : (Recovery.step k w (z 0) xs).1 <;> simp [cacheEq,eq]

def Sound (t : Alloc) (u a : Chunk) (p : Addr) (r : Plan b) : Prop :=
  let last := replay u a r.log
  Safe t u a r.log ∧ Frame a last p b ∧ Matches last p r.result

def Stable (t : Alloc) (u a : Chunk) (p : Addr) (b : Nat) (ops : Log) : Prop :=
  ∀ cur, is_uint8_chunk cur → Frame a cur p b → Safe t u cur ops ∧ replay u cur ops = cur

theorem advanceSound (k w : Nat) (z : Int) {prev : Plan b} {reads : Log}
    (typed : is_uint8_chunk a) (clean : is_uint8_chunk u) (live : valid_rw t p b)
    (ok : Sound t u a p prev) (fields : Stable t u a p b reads) :
    Sound t u a p (advance k w p z reads prev) := by
  unfold advance
  split
  · exact ok
  · rename_i xs hx
    let cur := replay u a prev.log
    have now : is_uint8_chunk cur := replayTyped clean typed _
    obtain ⟨safe,fr,atEnd⟩ := ok
    obtain ⟨sr,unchanged⟩ := fields cur now fr
    rw [← atEnd xs hx]
    obtain ⟨good,frame,out⟩ := roundSafe k w z u now live
    simp only [Sound,Plan.log,List.reverse_cons,List.flatten_append,List.flatten_cons,
      List.flatten_nil,List.append_nil,
      safeAppend,replayAppend]
    change replay u (replay u a prev.rows.reverse.flatten) reads = cur at unchanged
    rw [unchanged]
    refine ⟨⟨safe,sr,good⟩,transFrame fr frame,?_⟩
    intro ys eq
    obtain ⟨v,hv,h⟩ := Option.map_eq_some_iff.mp eq
    rw [← h,cacheEq]
    exact out v hv

theorem walkSound (k w : Nat) (z : Fin n → Int) (f : Fin n → Log)
    (typed : is_uint8_chunk a) (clean : is_uint8_chunk u) (live : valid_rw t p b)
    (zero : view a p b = fun _ => 0) (fields : ∀ j, Stable t u a p b (f j)) :
    Sound t u a p (walk b k w p z f) := by
  induction n with
  | zero =>
    refine ⟨trivial,reflFrame a p b,?_⟩
    intro xs h
    exact zero.trans (Option.some.inj h)
  | succ n ih =>
    rw [walk]
    exact advanceSound k w _ typed clean live
      (ih _ _ (fun j => fields j.succ)) (fields 0)

#print axioms roundSafe
#print axioms cacheEq
#print axioms walkResult
#print axioms walkSound
end LatticePost.Reference.CSource.Refine
