import RefineFrame

/-! Record the byte effects while interpreting the generated C control
    tree. Provider calls expose their input buffers as a contract, without
    assuming any particular implementation or order of internal reads. -/
namespace LatticePost.Reference.CSource.Refine
open Typed Recovery Recovery.Control
open Stream (Byte)
open Wire (ProfileId)
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

def callOps (m : Mode) (h : Sites) (len : Nat) : Call → Log
  | .load _ key => [.inspect h.key key]
  | .verify sig input => [.inspect h.sig sig,.inspect h.st input]
  | .copy => [.copy h.dst (shift h.st (layout m).head) len]
  | .cleanse => [.cleanse h.st (total m)]
  | _ => []

def effects (x : Input) (h : Sites) (s : State) : Action → Log
  | .clear => [.fill h.dst x.len]
  | .label => [.copy h.st h.lab (layout x.mode).label.length]
  | .tag => [.store (shift h.st (layout x.mode).label.length) x.tag]
  | .load => callOps x.mode h x.len (.load x.mode (x.key.getD []))
  | .verify => callOps x.mode h x.len (.verify (x.signature.getD [])
      ((s.header ++ s.body).take ((layout x.mode).head + x.len)))
  | .copy => callOps x.mode h x.len .copy
  | .cleanse => callOps x.mode h x.len .cleanse
  | _ => []

def checking (x : Input) (h : Sites) : Test → Log
  | .length => [lookup x.mode x.tag]
  | .decode =>
    match Wire.profile x.tag with
    | none => []
    | some i => lookup x.mode x.tag :: decodeOps x.mode i h.sig (shift h.st (layout x.mode).head) (x.signature.getD [])
  | _ => []

def record (x : Input) (h : Sites) : Code → State → Log
  | .done,_ | .invalid,_ => []
  | .next op rest,s => effects x h s op ++ record x h rest (act x s op)
  | .branch test yes no,s =>
    let r := probe x s test
    checking x h test ++ if r.1 then record x h yes r.2 else record x h no r.2

def events (m : Mode) (e : Provider) (h : Sites) (tag : Byte) (pk xs : Option Buffer)
    (writable : Bool) (len : Nat) :=
  record ⟨m,e,tag,pk,xs,writable,len⟩ h program {}

def tailOps (m : Mode) (h : Sites) (n : Nat) (r : Report) :=
  r.calls.flatMap (callOps m h n)

theorem eventsValid (m : Mode) (e : Provider) (h : Sites) (i : ProfileId) (pk xs : Buffer)
    (key : pk.length = (layout m).publicBytes)
    (sig : xs.length = (layout m).signatureBytes) :
    events m e h (Wire.code i) (some pk) (some xs) true (capacity m i) =
      .fill h.dst (capacity m i) :: lookup m (Wire.code i) :: (prepare m i h xs ++
        tailOps m h (capacity m i) (Recovery.candidate m i e pk xs)) := by
  have pos := Nat.ne_of_gt (widths m i).2.2.2
  simp only [events,program,record,probe,act,effects,checking,Option.isNone_some,
    Option.getD_some,key,sig,Loops.decodeAtEq,recognizedSize,Wire.profileCode,pos,ne_eq,
    not_true_eq_false,decide_false,Bool.not_true,Bool.false_eq_true,if_false,prepare,header,
    Recovery.candidate,List.append_assoc,List.cons_append,List.nil_append]
  cases hh : (Recovery.decode m i xs).1 with
  | none => rfl
  | some a =>
    have n : ((layout m).label ++ Wire.code i :: List.ofFn a).length =
        (layout m).head + capacity m i := by
      simp [← (labelLengths m).1]
      <;> omega
    have fr := List.take_of_length_le (Nat.le_of_eq n)
    simp only [Recovery.verify,Option.isSome_some,if_true,Option.map_some,Option.getD_some,
      Recovery.frame,List.cons_append,List.nil_append,fr,decide_eq_true_eq]
    cases e.key <;> cases e.context <;> simp only [Bool.and_self,Bool.false_and,
      Bool.and_false,Bool.false_eq_true,if_false,if_true]
    all_goals first | rfl | (
      by_cases hInit : e.init = 1 <;>
        by_cases hAccept : e.verify m pk xs ((layout m).label ++ Wire.code i :: List.ofFn a) = 1 <;>
        simp [hInit,hAccept] <;> rfl)

def entry (m : Mode) (e : Provider) (h : Sites) (tag : Byte) (pk xs : Option Buffer)
    (len : Nat) : Log :=
  match pk,xs with
  | some key,some sig =>
    if key.length ≠ (layout m).publicBytes ∨ sig.length ≠ (layout m).signatureBytes ∨
        len = 0 then []
    else lookup m tag :: (if len ≠ size m tag.val then [] else match Wire.profile tag with
      | none => []
      | some i => prepare m i h sig ++ tailOps m h len (Recovery.candidate m i e key sig))
  | _,_ => []

theorem eventsEq (m : Mode) (e : Provider) (h : Sites) (t : Byte) (pk xs : Option Buffer)
    (writable : Bool) (len : Nat) :
    events m e h t pk xs writable len =
      if writable then .fill h.dst len :: entry m e h t pk xs len else [] := by
  cases writable with
  | false => rfl
  | true =>
    cases pk with
    | none => rfl
    | some key =>
      cases xs with
      | none => rfl
      | some sig =>
        by_cases kc : key.length = (layout m).publicBytes
        · by_cases sc : sig.length = (layout m).signatureBytes
          · by_cases zero : len = 0
            · simp [events,program,record,probe,checking,effects,entry,kc,sc,zero]
            · by_cases le : len = size m t.val
              · cases hp : Wire.profile t with
                | none => rw [table,hp] at le; exact False.elim (zero le)
                | some i =>
                  have ht := (Wire.profileOnly _ _).mp hp
                  subst t
                  rw [recognizedSize] at le
                  subst len
                  rw [eventsValid _ _ _ _ _ _ kc sc]
                  simp [entry,kc,sc,zero,recognizedSize,hp]
              · simp [events,program,record,probe,checking,effects,entry,kc,sc,zero,le]
          · simp [events,program,record,probe,checking,effects,entry,kc,sc]
        · simp [events,program,record,probe,checking,effects,entry,kc]

#print axioms eventsValid
#print axioms eventsEq
end LatticePost.Reference.CSource.Refine
