import MemoryUpdate
import RecoveryPath

/-! Read nullable C arguments directly from the entry byte chunk. The
    successful copy source comes from the provider call, independently
    of the controller's output field. -/
namespace LatticePost.Reference.CSource.Typed
open Recovery (Mode layout Buffer zeros Provider Report Call)
open Stream (Byte)
set_option maxHeartbeats 1000000

structure Slice where
  ptr : Addr
  len : Nat

def Slice.present (s : Slice) := decide (s.ptr ≠ null)
def Slice.peek (s : Slice) (a : Chunk) : Option Buffer :=
  if s.present then some (read a s.ptr s.len) else none
def Slice.commit (s : Slice) (a : Chunk) (xs : Buffer) :=
  if s.present then write a s.ptr xs else a

theorem Slice.output (s : Slice) (a : Chunk) (xs : Buffer) (size : xs.length = s.len) :
    s.peek (s.commit a xs) = if s.present then some xs else none := by
  simp only [peek,commit]
  split
  · rw [← size,readWrite]
  · rfl

theorem Slice.unchanged {s q : Slice} {a : Chunk} {xs : Buffer} (size : xs.length = s.len)
    (sep : separated q.ptr q.len s.ptr s.len) : q.peek (s.commit a xs) = q.peek a := by
  unfold Slice.commit
  split
  · unfold Slice.peek
    rw [(writeFrame a s.ptr xs).preserve (q := q.ptr) (k := q.len) (by rwa [size])]
  · rfl

structure Request where
  mode : Mode
  tag : Byte
  pk : Slice
  sig : Slice
  dst : Slice

def Request.run (x : Request) (e : Provider) (a : Chunk) :=
  Recovery.Control.execute x.mode e x.tag (x.pk.peek a) (x.sig.peek a) x.dst.present x.dst.len

def verified : List Call → Buffer
  | [] => []
  | .verify _ input :: _ => input
  | _ :: rest => verified rest

def publication (x : Request) (r : Report) :=
  if r.status = 1 then (verified r.calls).drop (layout x.mode).head else zeros x.dst.len

def recoverHeap (x : Request) (e : Provider) (a : Chunk) :=
  x.dst.commit a (publication x (x.run e a))

theorem body (m : Mode) (tag : Byte) (data : Buffer) :
    (Recovery.frame m tag data).drop (layout m).head = data := by
  have h := (Recovery.labelLengths m).1
  rw [Recovery.frame,← h,List.drop_append,List.drop_eq_nil_of_le (by omega),
    Nat.add_sub_cancel_left,List.drop_succ_cons,List.drop_zero,List.nil_append]

theorem agrees (x : Request) (e : Provider) (a : Chunk) :
    let r := x.run e a
    (publication x r).length = x.dst.len ∧
    r.output = if x.dst.present then some (publication x r) else none := by
  simp only [Request.run,Recovery.Control.refinement]
  by_cases ok : (Recovery.recover x.mode e x.tag (x.pk.peek a) (x.sig.peek a)
      x.dst.present x.dst.len).status = 1
  · obtain ⟨key,sig,i,msg,present,_,_,_,_,_,len,_,eq⟩ := (Recovery.success ..).mp ok
    rw [eq]
    simp only [publication,Recovery.published,verified,if_true,body,List.length_ofFn,len,present]
    exact ⟨trivial,trivial⟩
  · rw [Recovery.failure _ _ _ _ _ _ _ ok]
    simp only [publication,ok,if_false,zeros,List.length_replicate]
    exact ⟨trivial,trivial⟩

theorem recovery (x : Request) (e : Provider) (a : Chunk)
    (typed : is_uint8_chunk a)
    (key : separated x.pk.ptr x.pk.len x.dst.ptr x.dst.len)
    (sig : separated x.sig.ptr x.sig.len x.dst.ptr x.dst.len) :
    let b := recoverHeap x e a
    is_uint8_chunk b ∧ x.dst.peek b = (x.run e a).output ∧
    x.pk.peek b = x.pk.peek a ∧ x.sig.peek b = x.sig.peek a ∧
    (∀ q, separated q 1 x.dst.ptr x.dst.len → b q = a q) := by
  obtain ⟨size,out⟩ := agrees x e a
  refine ⟨?_,(x.dst.output a _ size).trans out.symm,Slice.unchanged size key,
    Slice.unchanged size sig,?_⟩
  · unfold recoverHeap Slice.commit
    split
    · exact writeTyped typed _ _
    · exact typed
  · intro q sep
    unfold recoverHeap Slice.commit
    split
    · exact frameIff.mp (writeFrame a x.dst.ptr (publication x (x.run e a))) _ (by rwa [size])
    · rfl

/-- A returning call with the WP frame and the observed verification
    input has a unique external byte chunk. Internal stack locations are
    hidden at return. Each observer index uses the same call and reply. -/
structure Returned (x : Request) (r : Report) (a b : Chunk) : Prop where
  typed : is_uint8_chunk b
  absent : x.dst.present = false → b = a
  assigned : Frame a b x.dst.ptr x.dst.len
  failed : x.dst.present = true → r.status ≠ 1 →
    ∀ j : Fin x.dst.len, b (shift x.dst.ptr j.val) = 0
  observed : x.dst.present = true → r.status = 1 →
    ∃ (v : Chunk) (p : Addr),
      verified r.calls = read v p ((layout x.mode).head + x.dst.len) ∧
      ∀ j : Fin x.dst.len, b (shift x.dst.ptr j.val) =
        v (shift p ((layout x.mode).head + j.val : Nat))

theorem externalEq {x : Request} {e : Provider} {a b : Chunk}
    (post : Returned x (x.run e a) a b) : b = recoverHeap x e a := by
  unfold recoverHeap Slice.commit
  split
  · rename_i live
    rw [unique post.typed post.assigned]
    apply congrArg (write a x.dst.ptr)
    unfold publication
    split
    · rename_i ok
      obtain ⟨v,p,input,seen⟩ := post.observed live ok
      rw [input,dropRead]
      unfold read
      congr 1
      funext j
      simp only [view,line,byte,seen j,shiftShift,Int.natCast_add]
    · rename_i bad
      have eq : view b x.dst.ptr x.dst.len = fun _ => 0 := by
        funext j
        simp only [view,line,byte,post.failed live bad j]
        rfl
      rw [read,eq,zeros]
      apply List.ext_getElem <;> simp
  · exact post.absent (Bool.eq_false_iff.mpr ‹_›)

#print axioms agrees
#print axioms recovery
#print axioms externalEq
end LatticePost.Reference.CSource.Typed
