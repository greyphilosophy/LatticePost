import Codec44

/-! A lossless event comparison for a reference mode that obtains an ordinary
    signature on every attempt and tests the public decoder afterwards.
    This does not simulate the interval signer or bound ordinary hardness. -/
namespace LatticePost.Recall44
open Stream Wire
abbrev Packet := Byte × List Byte
abbrev Ordinary := List Byte × List Byte

def frame (tag : Byte) (body : List Byte) := Codec44.label ++ tag :: body

def decode (p : Packet) : Option (List Byte) := do
  guard (p.2.length = 2420)
  let i ← profile p.1
  let body ← Codec44.recover i (front 2304 (p.2.drop 32))
  return List.ofFn body

/-- An ordinary verification request supplies both frame and signature. -/
def checkPair (p : Packet) (body : List Byte) : Ordinary :=
  (frame p.1 body, p.2)

/-- Each entry records one ordinary signing call, including any whose
    signature the recovery layer discards. -/
structure Draw where
  tag : Byte
  requested : List Byte
  signature : List Byte

def packet (d : Draw) : Packet := (d.tag,d.signature)
def signed (d : Draw) : Ordinary := (frame d.tag d.requested,d.signature)
def release (d : Draw) : Option Packet :=
  if decode (packet d) = some d.requested then some (packet d) else none

/-- A discarded ordinary signature cannot invalidate freshness. The tag is
    in the authenticated frame, and the decoder is deterministic. -/
theorem sameHistory (history : List Draw) (p : Packet) (body : List Byte)
    (valid : decode p = some body) :
    checkPair p body ∈ history.map signed ↔ p ∈ history.filterMap release := by
  rw [List.mem_map,List.mem_filterMap]
  constructor
  · rintro ⟨d,mem,eq⟩
    have msg := congrArg Prod.fst eq
    have sig := congrArg Prod.snd eq
    change frame d.tag d.requested = frame p.1 body at msg
    have both := List.append_cancel_left msg
    have tag := (List.cons.inj both).1
    have req := (List.cons.inj both).2
    have same : packet d = p := Prod.ext tag sig
    exact ⟨d,mem,by simp only [release,same,valid,req,if_true]⟩
  · rintro ⟨d,mem,eq⟩
    unfold release at eq
    split at eq
    · rename_i kept
      have same := Option.some.inj eq
      rw [same,valid] at kept
      refine ⟨d,mem,?_⟩
      rw [← same,Option.some.inj kept]
      rfl
    · cases eq

def recallWin (verify : Ordinary → Prop) (issued : List Packet) (p : Packet) :=
  ∃ body, decode p = some body ∧ verify (checkPair p body) ∧ p ∉ issued

def ordinaryWin (verify : Ordinary → Prop) (issued : List Ordinary) (s : Ordinary) :=
  verify s ∧ s ∉ issued

/-- The public output conversion makes no signing or hash requests. -/
def convert (p : Packet) := (decode p).map (checkPair p)

/-- Exact win event, for every history and verifier. The converted player
    abstains when the packet does not decode. -/
theorem transfer (verify : Ordinary → Prop) (history : List Draw) (p : Packet) :
    recallWin verify (history.filterMap release) p ↔
    ∃ s, convert p = some s ∧ ordinaryWin verify (history.map signed) s := by
  constructor
  · rintro ⟨body,ok,accepted,fresh⟩
    exact ⟨checkPair p body,by simp [convert,ok],accepted,
      fun old => fresh ((sameHistory history p body ok).mp old)⟩
  · rintro ⟨s,h,accepted,fresh⟩
    unfold convert at h
    cases ok : decode p with
    | none => simp [ok] at h
    | some body =>
      simp only [ok,Option.map_some,Option.some.injEq] at h
      subst s
      exact ⟨body,ok,accepted,fun old => fresh ((sameHistory history p body ok).mpr old)⟩

/-- This special case also applies to the interval experiment when no
    signing attempts are allowed, using the very same ordinary key. -/
theorem noAttempts (verify : Ordinary → Prop) (p : Packet) :
    recallWin verify [] p ↔ ∃ s, convert p = some s ∧ ordinaryWin verify [] s :=
  transfer verify [] p

#print axioms sameHistory
#print axioms transfer
#print axioms noAttempts
end LatticePost.Recall44
