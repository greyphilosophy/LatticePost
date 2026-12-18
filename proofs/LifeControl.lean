import LifeSource
import KeySetup

/-! The constructor accepts only exact export sizes and return code 1.
    Keep the reported lengths independent of the provider's byte buffers.
    The three acquisitions precede the first handle test. -/
namespace LatticePost.Reference.CSource.Lifetime
open Recovery (Mode Buffer layout zeros)
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

structure Input where
  writable : Bool
  len : Nat
  budget : Nat

structure Provider where
  signer : Bool
  scratch : Bool
  pair : Bool
  publicReply : Int
  publicLen : Nat
  privateReply : Int
  privateLen : Nat

def privateBytes : Mode → Nat
  | .small => 2560
  | .large => 4032

def check (m : Mode) (x : Input) (e : Provider) (expanded : Bool) : Test → Bool
  | .writable => x.writable
  | .budget => decide (x.budget ≠ 0)
  | .size => decide (x.len = (layout m).publicBytes)
  | .signer => e.signer
  | .scratch => e.scratch
  | .pair => e.pair
  | .readPublic => decide (e.publicReply = 1)
  | .publicSize => decide (e.publicLen = (layout m).publicBytes)
  | .readPrivate => decide (e.privateReply = 1)
  | .privateSize => decide (e.privateLen = privateBytes m)
  | .expand => expanded

def effects : Test → List Action
  | .readPublic => [.readPublic]
  | .readPrivate => [.readPrivate]
  | .expand => [.expand]
  | _ => []

structure Trace where
  success : Bool
  calls : List Action
  deriving DecidableEq, Repr

def emit (ops : List Action) (t : Trace) : Trace := ⟨t.success,ops ++ t.calls⟩

def run (test : Test → Bool) : Code → Trace
  | .success => ⟨true,[]⟩
  | .failure => ⟨false,[]⟩
  | .next op rest => emit [op] (run test rest)
  | .branch t yes no => emit (effects t) (if test t then run test yes else run test no)

def trace (m : Mode) (x : Input) (e : Provider) (expanded : Bool) :=
  run (check m x e expanded) program

def valid (m : Mode) (x : Input) :=
  x.writable && decide (x.budget ≠ 0) && decide (x.len = (layout m).publicBytes)

def acquired (e : Provider) := e.signer && e.scratch && e.pair

def publicOK (m : Mode) (e : Provider) :=
  decide (e.publicReply = 1) && decide (e.publicLen = (layout m).publicBytes)

def privateOK (m : Mode) (e : Provider) :=
  decide (e.privateReply = 1) && decide (e.privateLen = privateBytes m)

def eligible (m : Mode) (x : Input) (e : Provider) :=
  valid m x && acquired e && publicOK m e && privateOK m e

def exports (m : Mode) (e : Provider) : List Action :=
  if acquired e then
    if publicOK m e then
      if privateOK m e then [.readPublic,.readPrivate,.expand]
      else [.readPublic,.readPrivate]
    else [.readPublic]
  else []

def beginCalls : List Action := [.clear,.allocate,.scratch,.generate,.capacity]

def endCalls (ok : Bool) : List Action :=
  [.freePair,.freeRaw] ++ (if ok then [.publish,.install] else [.freeKey])

def schedule (m : Mode) (x : Input) (e : Provider) (ok : Bool) : List Action :=
  if valid m x then beginCalls ++ exports m e ++ endCalls ok
  else if x.writable then [.clear] else []

theorem order (m : Mode) (x : Input) (e : Provider) (expanded : Bool) :
    trace m x e expanded =
      let ok := eligible m x e && expanded
      ⟨ok,schedule m x e ok⟩ := by
  unfold trace program
  simp only [run,check,effects,schedule,eligible,valid,exports,acquired,publicOK,privateOK,
    beginCalls,endCalls]
  by_cases out : x.writable = true
  case neg => simp only [Bool.eq_false_iff.mpr out]; rfl
  simp only [out]
  by_cases live : decide (x.budget ≠ 0) = true
  case neg => simp only [Bool.eq_false_iff.mpr live]; rfl
  simp only [live]
  by_cases size : decide (x.len = (layout m).publicBytes) = true
  case neg => simp only [Bool.eq_false_iff.mpr size]; rfl
  simp only [size]
  by_cases key : e.signer = true
  case neg => simp only [Bool.eq_false_iff.mpr key]; rfl
  simp only [key]
  by_cases raw : e.scratch = true
  case neg => simp only [Bool.eq_false_iff.mpr raw]; rfl
  simp only [raw]
  by_cases pair : e.pair = true
  case neg => simp only [Bool.eq_false_iff.mpr pair]; rfl
  simp only [pair]
  by_cases pub : decide (e.publicReply = 1) = true
  case neg => simp only [Bool.eq_false_iff.mpr pub]; rfl
  simp only [pub]
  by_cases pubLen : decide (e.publicLen = (layout m).publicBytes) = true
  case neg => simp only [Bool.eq_false_iff.mpr pubLen]; rfl
  simp only [pubLen]
  by_cases priv : decide (e.privateReply = 1) = true
  case neg => simp only [Bool.eq_false_iff.mpr priv]; rfl
  simp only [priv]
  by_cases privLen : decide (e.privateLen = privateBytes m) = true
  case neg => simp only [Bool.eq_false_iff.mpr privLen]; rfl
  simp only [privLen]
  by_cases ok : expanded = true
  · subst expanded; rfl
  · simp only [Bool.eq_false_iff.mpr ok]; rfl

structure Memory where
  out : Option Buffer := none
  left : Nat := 0

def act (x : Input) (pk : Buffer) (s : Memory) : Action → Memory
  | .clear => {s with out := some (zeros x.len)}
  | .publish => {s with out := some pk}
  | .install => {s with left := x.budget}
  | _ => s

def memory (x : Input) (pk : Buffer) (calls : List Action) :=
  calls.foldl (act x pk) {}

theorem memoryEq (m : Mode) (x : Input) (e : Provider) (expanded : Bool) (pk : Buffer) :
    memory x pk (trace m x e expanded).calls =
    if (trace m x e expanded).success then ⟨some pk,x.budget⟩
    else ⟨if x.writable then some (zeros x.len) else none,0⟩ := by
  rw [order]
  by_cases v : valid m x = true
  · have w : x.writable = true := by simp [valid] at v; exact v.1.1
    simp only [schedule,v,if_true,w,beginCalls,endCalls,exports,memory]
    repeat' first | rfl | split
  · simp [eligible,schedule,v,memory]
    cases x.writable <;> rfl

#print axioms order
#print axioms memoryEq
end LatticePost.Reference.CSource.Lifetime
