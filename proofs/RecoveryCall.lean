import RecoveryLayout

/-! Source-order model of lp_recover. Inputs are live disjoint slices of
    their advertised lengths or absent pointers. Provider handles are opaque.
    The boundary records calls, including failed allocation and cleanup. -/
namespace LatticePost.Reference.CSource.Recovery
open Stream (Byte)
open Wire (ProfileId)
open Seeded (Bytes)
abbrev Buffer := List Byte

structure Provider where
  key : Bool
  context : Bool
  init : Int
  verify : Mode → Buffer → Buffer → Buffer → Int

inductive Call
  | load (m : Mode) (key : Buffer)
  | allocate
  | init
  | verify (signature input : Buffer)
  | copy
  | freeContext
  | freeKey
  | cleanse
  deriving DecidableEq

structure Report where
  status : Int
  output : Option Buffer
  decisions : List Decision
  calls : List Call

def frame (m : Mode) (t : Byte) (body : Buffer) := (layout m).label ++ t :: body
def zeros (len : Nat) : Buffer := List.replicate len 0

def early (len : Nat) : Report := ⟨0,some (zeros len),[],[]⟩
def noOutput : Report := ⟨0,none,[],[]⟩
def cleanup : List Call := [.freeContext,.freeKey,.cleanse]

def verify (m : Mode) (e : Provider) (pk xs input body : Buffer)
    (ds : List Decision) : Report :=
  let start : List Call := [.load m pk,.allocate]
  let zero := some (zeros body.length)
  if e.key && e.context then
    let ready := start ++ [.init]
    if e.init = 1 then
      let v := e.verify m pk xs input
      let calls := ready ++ [.verify xs input]
      if v = 1 then ⟨1,some body,ds,calls ++ .copy :: cleanup⟩
      else ⟨if v = 0 then 0 else -2,zero,ds,calls ++ cleanup⟩
    else ⟨-2,zero,ds,ready ++ cleanup⟩
  else ⟨-2,zero,ds,start ++ cleanup⟩

def candidate (m : Mode) (i : ProfileId) (e : Provider) (pk xs : Buffer) : Report :=
  let result := decode m i xs
  match result.1 with
  | none => ⟨0,some (zeros (capacity m i)),result.2,[.cleanse]⟩
  | some a =>
    let body := List.ofFn a
    verify m e pk xs (frame m (Wire.code i) body) body result.2

/-- Null pointers need no fictitious input bytes. A null output precedes
    clearing. A valid output is zeroed even if the requested size is wrong. -/
def recover (m : Mode) (e : Provider) (t : Byte) (pk xs : Option Buffer)
    (writable : Bool) (len : Nat) : Report :=
  if writable then
    match pk,xs with
    | some key,some sig =>
      if key.length ≠ (layout m).publicBytes ∨ sig.length ≠ (layout m).signatureBytes ∨
          len = 0 ∨ len ≠ size m t.val then early len
      else
        match Wire.profile t with
        | none => early len
        | some i => candidate m i e key sig
    | _,_ => early len
  else noOutput

def ready (e : Provider) := e.key = true ∧ e.context = true ∧ e.init = 1

def accepted (m : Mode) (i : ProfileId) (e : Provider) (pk xs : Buffer)
    (a : Bytes (capacity m i)) :=
  (decode m i xs).1 = some a ∧ ready e ∧
    e.verify m pk xs (frame m (Wire.code i) (List.ofFn a)) = 1

def published (m : Mode) (i : ProfileId) (pk xs : Buffer) (a : Bytes (capacity m i)) : Report :=
  ⟨1,some (List.ofFn a),publicTrace i (layout m).count a,
    [.load m pk,.allocate,.init,.verify xs (frame m (Wire.code i) (List.ofFn a)),
     .copy,.freeContext,.freeKey,.cleanse]⟩

theorem verified (m : Mode) (e : Provider) (pk xs input body : Buffer) (ds : List Decision) :
    (verify m e pk xs input body ds).status = 1 ↔
      ready e ∧ e.verify m pk xs input = 1 := by
  unfold verify ready
  dsimp only
  simp only [Bool.and_eq_true]
  by_cases key : e.key = true <;> by_cases ctx : e.context = true <;>
    by_cases init : e.init = 1 <;> by_cases val : e.verify m pk xs input = 1 <;>
    simp [key, ctx, init, val] <;> split <;> decide

theorem candidateOK (m : Mode) (i : ProfileId) (e : Provider) (pk xs : Buffer) :
    (candidate m i e pk xs).status = 1 ↔ ∃ a, accepted m i e pk xs a := by
  unfold candidate accepted
  dsimp only
  cases h : (decode m i xs).1 with
  | none => simp
  | some a => simp [verified]

theorem publish (m : Mode) (i : ProfileId) (e : Provider) (pk xs : Buffer)
    (a : Bytes (capacity m i)) (ok : accepted m i e pk xs a) :
    candidate m i e pk xs = published m i pk xs a := by
  obtain ⟨dec,⟨key,ctx,init⟩,reply⟩ := ok
  simp only [candidate,dec,decisionsOfSuccess m i xs a dec,verify,key,ctx,init,reply,
    Bool.and_self,if_true]
  rfl

theorem recognizedSize (m : Mode) (i : ProfileId) :
    size m (Wire.code i).val = capacity m i := by
  rw [table,Wire.profileCode]; rfl

theorem validCall (m : Mode) (e : Provider) (i : ProfileId) (pk xs : Buffer)
    (key : pk.length = (layout m).publicBytes)
    (sig : xs.length = (layout m).signatureBytes) :
    recover m e (Wire.code i) (some pk) (some xs) true (capacity m i) =
      candidate m i e pk xs := by
  have pos := (widths m i).2.2.2
  simp [recover,key,sig,recognizedSize,Wire.profileCode,Nat.ne_of_gt pos]

/-- A successful call yields a payload, with the exact verification
    arguments, copy, cleanup order and decoder observations. -/
theorem success (m : Mode) (e : Provider) (t : Byte) (pk xs : Option Buffer)
    (writable : Bool) (len : Nat) :
    (recover m e t pk xs writable len).status = 1 ↔
    ∃ key sig i a, writable = true ∧ pk = some key ∧ xs = some sig ∧ Wire.code i = t ∧
      key.length = (layout m).publicBytes ∧ sig.length = (layout m).signatureBytes ∧
      len = capacity m i ∧ accepted m i e key sig a ∧
      recover m e t pk xs writable len = published m i key sig a := by
  constructor
  · intro h
    cases writable with
    | false => simp [recover,noOutput] at h
    | true =>
      cases pk with
      | none => simp [recover,early] at h
      | some key =>
        cases xs with
        | none => simp [recover,early] at h
        | some sig =>
          by_cases valid : key.length = (layout m).publicBytes ∧
              sig.length = (layout m).signatureBytes ∧ len ≠ 0 ∧ len = size m t.val
          · obtain ⟨k,s,nonzero,sz⟩ := valid
            cases ht : Wire.profile t with
            | none => rw [table,ht] at sz; exact False.elim (nonzero sz)
            | some i =>
              have tag := (Wire.profileOnly t i).mp ht
              subst t
              rw [recognizedSize] at sz
              subst len
              rw [validCall _ _ _ _ _ k s,candidateOK] at h
              obtain ⟨a,ok⟩ := h
              exact ⟨key,sig,i,a,rfl,rfl,rfl,rfl,k,s,rfl,ok,
                (validCall _ _ _ _ _ k s).trans (publish m i e key sig a ok)⟩
          · have bad : key.length ≠ (layout m).publicBytes ∨ sig.length ≠ (layout m).signatureBytes ∨
                len = 0 ∨ len ≠ size m t.val := by omega
            simp [recover,bad,early] at h
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,report⟩
    rw [report]; rfl

theorem failure (m : Mode) (e : Provider) (t : Byte) (pk xs : Option Buffer)
    (writable : Bool) (len : Nat) (bad : (recover m e t pk xs writable len).status ≠ 1) :
    (recover m e t pk xs writable len).output = if writable then some (zeros len) else none := by
  cases writable with
  | false => rfl
  | true =>
    cases pk with
    | none => rfl
    | some key =>
      cases xs with
      | none => rfl
      | some sig =>
        simp only [recover,if_true] at bad ⊢
        split at bad
        · rename_i invalid
          rw [if_pos invalid]; rfl
        · rename_i good
          rw [if_neg good]
          have lenEq : len = size m t.val := by omega
          cases hp : Wire.profile t with
          | none => rfl
          | some i =>
            rw [hp] at bad
            rw [table,hp] at lenEq
            change len = capacity m i at lenEq
            subst len
            simp only [candidate] at bad ⊢
            cases dec : (decode m i sig).1 with
            | none => rfl
            | some a =>
              rw [dec] at bad
              simp only [verify,List.length_ofFn] at bad ⊢
              split
              · split
                · split
                  · simp_all
                  · rfl
                · rfl
              · rfl

#print axioms verified
#print axioms candidateOK
#print axioms publish
#print axioms validCall
#print axioms success
#print axioms failure
end LatticePost.Reference.CSource.Recovery
