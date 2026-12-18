import RecoveryProgram
import RecoveryLoops

/-! Interpret the control tree emitted from the C wrapper. The memory
    interface consists of disjoint live slices and a local frame. The
    decoder supplies a body and decisions. Provider events are explicit. -/
namespace LatticePost.Reference.CSource.Recovery.Control
open Stream (Byte)
open Wire (ProfileId)
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

structure Input where
  mode : Mode
  provider : Provider
  tag : Byte
  key : Option Buffer
  signature : Option Buffer
  writable : Bool
  len : Nat

structure State where
  header : Buffer := []
  body : Buffer := []
  pub : Bool := false
  ctx : Bool := false
  reply : Int := -2
  status : Int := -2
  output : Option Buffer := none
  decisions : List Decision := []
  calls : List Call := []

def act (x : Input) (s : State) : Action → State
  | .allocateFrame => {s with header := [], body := []}
  | .clear => {s with output := some (zeros x.len)}
  | .label => {s with header := (layout x.mode).label}
  | .tag => {s with header := s.header ++ [x.tag]}
  | .invalid => {s with status := 0}
  | .load => {s with pub := x.provider.key,
                       calls := s.calls ++ [.load x.mode (x.key.getD [])]}
  | .allocate => {s with ctx := x.provider.context, calls := s.calls ++ [.allocate]}
  | .error => {s with status := -2}
  | .verify =>
    let sig := x.signature.getD []
    let input := (s.header ++ s.body).take ((layout x.mode).head + x.len)
    {s with reply := x.provider.verify x.mode (x.key.getD []) sig input,
            calls := s.calls ++ [.verify sig input]}
  | .copy => {s with output := some (s.body.take x.len), calls := s.calls ++ [.copy]}
  | .ok => {s with status := 1}
  | .freeContext => {s with ctx := false, calls := s.calls ++ [.freeContext]}
  | .freeKey => {s with pub := false, calls := s.calls ++ [.freeKey]}
  | .cleanse => {s with header := [], body := [], calls := s.calls ++ [.cleanse]}

def probe (x : Input) (s : State) : Test → Bool × State
  | .nullOutput => (!x.writable,s)
  | .nullKey => (x.key.isNone,s)
  | .nullSignature => (x.signature.isNone,s)
  | .keySize => (decide ((x.key.getD []).length ≠ (layout x.mode).publicBytes),s)
  | .signatureSize => (decide ((x.signature.getD []).length ≠ (layout x.mode).signatureBytes),s)
  | .empty => (decide (x.len = 0),s)
  | .length => (decide (x.len ≠ size x.mode x.tag.val),s)
  | .decode =>
    match Wire.profile x.tag with
    | none => (false,s)
    | some i =>
      let r := Loops.decodeAt x.mode i (x.signature.getD [])
      (r.1.isSome,{s with decisions := r.2, body := (r.1.map List.ofFn).getD []})
  | .haveKey => (s.pub,s)
  | .haveContext => (s.ctx,s)
  | .init => (decide (x.provider.init = 1),{s with calls := s.calls ++ [.init]})
  | .accepted => (decide (s.reply = 1),s)
  | .rejected => (decide (s.reply = 0),s)

def run (x : Input) : Code → State → Report
  | .invalid, s => ⟨0,s.output,s.decisions,s.calls⟩
  | .done, s => ⟨s.status,s.output,s.decisions,s.calls⟩
  | .next op rest, s => run x rest (act x s op)
  | .branch test yes no, s =>
    let r := probe x s test
    if r.1 then run x yes r.2 else run x no r.2

def execute (m : Mode) (e : Provider) (t : Byte) (pk xs : Option Buffer)
    (writable : Bool) (len : Nat) :=
  run ⟨m,e,t,pk,xs,writable,len⟩ program {}

private theorem valid (m : Mode) (e : Provider) (i : ProfileId) (pk xs : Buffer)
    (key : pk.length = (layout m).publicBytes)
    (sig : xs.length = (layout m).signatureBytes) :
    execute m e (Wire.code i) (some pk) (some xs) true (capacity m i) =
      candidate m i e pk xs := by
  have pos := Nat.ne_of_gt (widths m i).2.2.2
  simp only [execute,program,run,probe,act,Option.isNone_some,Option.getD_some,key,sig,
    Loops.decodeAtEq,recognizedSize,Wire.profileCode,pos,ne_eq,not_true_eq_false,decide_false,
    Bool.not_true,Bool.false_eq_true,if_false,candidate]
  cases h : (decode m i xs).1 with
  | none => rfl
  | some a =>
    have n : (frame m (Wire.code i) (List.ofFn a)).length =
        (layout m).head + capacity m i := by
      simp [frame,← (labelLengths m).1]
      <;> omega
    have fr : ((layout m).label ++ Wire.code i :: List.ofFn a).take
        ((layout m).head + capacity m i) = frame m (Wire.code i) (List.ofFn a) :=
      List.take_of_length_le (Nat.le_of_eq n)
    have cp : (List.ofFn a).take (capacity m i) = List.ofFn a :=
      List.take_of_length_le (Nat.le_of_eq (List.length_ofFn (f := a)))
    simp only [verify,Option.isSome_some,if_true,Option.map_some,Option.getD_some,
      List.length_ofFn,List.append_assoc,List.cons_append,List.nil_append,fr,cp,cleanup,
      decide_eq_true_eq]
    cases e.key <;> cases e.context <;> simp
    split
    · split
      · rfl
      · split <;> rfl
    · rfl

theorem refinement (m : Mode) (e : Provider) (t : Byte) (pk xs : Option Buffer)
    (writable : Bool) (len : Nat) :
    execute m e t pk xs writable len = recover m e t pk xs writable len := by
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
            · simp [execute,program,run,probe,act,recover,kc,sc,zero,early]
            · by_cases le : len = size m t.val
              · cases hp : Wire.profile t with
                | none => rw [table,hp] at le; exact False.elim (zero le)
                | some i =>
                  have ht := (Wire.profileOnly _ _).mp hp
                  subst t
                  rw [recognizedSize] at le
                  subst len
                  rw [valid _ _ _ _ _ kc sc,validCall _ _ _ _ _ kc sc]
              · simp [execute,program,run,probe,act,recover,kc,sc,zero,le,early]
          · simp [execute,program,run,probe,act,recover,kc,sc,early]
        · simp [execute,program,run,probe,act,recover,kc,early]

#print axioms refinement
end LatticePost.Reference.CSource.Recovery.Control
