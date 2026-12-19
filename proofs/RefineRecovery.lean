import RefineEntry

/-! Public refinement theorem for lp_recover. The caller supplies live
    argument ranges and fresh storage, with no hypothesis on intermediate
    bytes, final output or a successful return. -/
namespace LatticePost.Reference.CSource.Refine
open Typed Recovery
set_option maxHeartbeats 1800000

def sites (x : Request) (st lab : Addr) : Sites :=
  ⟨st,lab,x.pk.ptr,x.sig.ptr,x.dst.ptr⟩

def trace (x : Request) (st lab : Addr) (e : Provider) (a : Chunk) :=
  events x.mode e (sites x st lab) x.tag (x.pk.peek a) (x.sig.peek a) x.dst.present x.dst.len

structure Locals (t : Alloc) (a : Chunk) (x : Request) (st lab : Addr) : Prop where
  stack : valid_rw t st (total x.mode)
  label : valid_rd t lab (layout x.mode).label.length
  contents : read a lab (layout x.mode).label.length = (layout x.mode).label
  apart : separated st (total x.mode) lab (layout x.mode).label.length
  key : separated st (total x.mode) x.pk.ptr x.pk.len
  sig : separated st (total x.mode) x.sig.ptr x.sig.len
  dst : separated st (total x.mode) x.dst.ptr x.dst.len
  immutable : separated lab (layout x.mode).label.length x.dst.ptr x.dst.len

structure Live (t : Alloc) (x : Request) : Prop where
  key : x.pk.present = true → valid_rd t x.pk.ptr x.pk.len
  sig : x.sig.present = true → valid_rd t x.sig.ptr x.sig.len
  dst : x.dst.present = true → valid_rw t x.dst.ptr x.dst.len
  keySep : separated x.pk.ptr x.pk.len x.dst.ptr x.dst.len
  sigSep : separated x.sig.ptr x.sig.len x.dst.ptr x.dst.len

variable {x : Request} {t : Alloc} {a u : Chunk} {st lab : Addr}

theorem allowed (args : Live t x) (loc : Locals t a x st lab) (dst : x.dst.present = true) :
    Allowed t a x.mode (sites x st lab) (x.pk.peek a) (x.sig.peek a) x.dst.len := by
  intro key sig hk hs kl sl
  simp only [Slice.peek] at hk hs
  split at hk <;> try contradiction
  split at hs <;> try contradiction
  rename_i pk sg
  obtain rfl := Option.some.inj hk
  obtain rfl := Option.some.inj hs
  rw [readLength] at kl sl
  have w : Workspace t x.mode (sites x st lab) :=
    ⟨loc.stack,loc.label,by rw [← sl]; exact args.sig sg,loc.apart,by rw [← sl]; exact loc.sig⟩
  have ready : Ready t x.mode (sites x st lab) x.dst.len :=
    ⟨w,by rw [← kl]; exact args.key pk,args.dst dst,by rw [← kl]; exact loc.key,loc.dst⟩
  exact ⟨ready,by rw [← kl]; exact args.keySep,by rw [← sl]; exact args.sigSep,loc.immutable,
    by rw [← kl]; rfl,by rw [← sl]; rfl,loc.contents⟩

theorem recoverySafe (e : Provider) (typed : is_uint8_chunk a) (clean : is_uint8_chunk u)
    (args : Live t x) (loc : Locals t a x st lab) :
    let ops := trace x st lab e a
    Safe t u a ops ∧ Frame (recoverHeap x e a) (replay u a ops) st (total x.mode) := by
  have out := (agrees x e a).2
  simp only [trace,eventsEq,recoverHeap,Slice.commit]
  split
  · rename_i dst
    have ok := entrySafe e x.tag (x.pk.peek a) (x.sig.peek a) typed clean
      (args.dst dst) (allowed args loc dst)
    rw [if_pos dst] at out
    unfold Request.run at out ⊢
    rw [Control.refinement,dst] at out ⊢
    dsimp only at ok
    rw [out] at ok
    exact ok
  · exact ⟨trivial,reflFrame a st (total x.mode)⟩

/-- Any operation in the actual traversal of the generated control tree.
    Every recorded load or observed input agrees with the current chunk.
    Constraints on the next step include the suffix after this operation. -/
theorem intermediate (e : Provider) (typed : is_uint8_chunk a) (clean : is_uint8_chunk u)
    (args : Live t x) (loc : Locals t a x st lab)
    (pre : Log) (op : Event) (post : Log) (atOp : trace x st lab e a = pre ++ op :: post) :
    let before := replay u a pre
    let after := replay u a (pre ++ [op])
    is_uint8_chunk before ∧ op.allowed t before ∧ after = op.apply u before ∧
      is_uint8_chunk after ∧ Safe t u after post :=
  allSteps (recoverySafe e typed clean args loc).1 clean typed pre op post atOp

theorem recoveryRefines (e : Provider) (typed : is_uint8_chunk a) (clean : is_uint8_chunk u)
    (args : Live t x) (loc : Locals t a x st lab) :
    let ops := trace x st lab e a
    let last := replay u a ops
    Safe t u a ops ∧ is_uint8_chunk last ∧ x.dst.peek last = (x.run e a).output ∧
      x.pk.peek last = x.pk.peek a ∧ x.sig.peek last = x.sig.peek a ∧
      (∀ q, separated q 1 st (total x.mode) → last q = recoverHeap x e a q) := by
  obtain ⟨ok,fr⟩ := recoverySafe e typed clean args loc
  obtain ⟨_,out,key,sig,_⟩ := Typed.recovery x e a typed args.keySep args.sigSep
  refine ⟨ok,replayTyped clean typed _,?_,?_,?_,frameIff.mp fr⟩
  · rw [← out,Slice.peek,Slice.peek,fr.preserve (flip loc.dst)]
  · rw [← key,Slice.peek,Slice.peek,fr.preserve (flip loc.key)]
  · rw [← sig,Slice.peek,Slice.peek,fr.preserve (flip loc.sig)]

#print axioms recoverySafe
#print axioms intermediate
#print axioms recoveryRefines
end LatticePost.Reference.CSource.Refine
