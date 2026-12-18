import LifeControl

/-! Check actual constructor events against an independent ownership
    protocol. Each acquisition reserves a slot even on a null reply.
    Only a live slot permits use. A cleanup invocation consumes the slot. -/
namespace LatticePost.Reference.CSource.Lifetime
open Recovery (Mode)
set_option maxHeartbeats 1200000

structure Heap where
  key : Option Bool := none
  raw : Option Bool := none
  pair : Option Bool := none
  deriving DecidableEq, Repr

def vacant : Heap := {}
def retained : Heap := { key := some true }
def acquiredHeap (e : Provider) : Heap :=
  ⟨some e.signer,some e.scratch,some e.pair⟩

def move (e : Provider) (s : Heap) : Action → Option Heap
  | .allocate => if s.key.isNone then some {s with key := some e.signer} else none
  | .scratch => if s.raw.isNone then some {s with raw := some e.scratch} else none
  | .generate => if s.pair.isNone then some {s with pair := some e.pair} else none
  | .freePair => if s.pair.isSome then some {s with pair := none} else none
  | .freeRaw => if s.raw.isSome then some {s with raw := none} else none
  | .freeKey => if s.key.isSome then some {s with key := none} else none
  | .readPublic | .readPrivate | .expand =>
    if s = ⟨some true,some true,some true⟩ then some s else none
  | .install | .publish => if s = retained then some s else none
  | .clear | .capacity => some s

def replay (e : Provider) (s : Heap) : List Action → Option Heap
  | [] => some s
  | op::ops => (move e s op).bind fun next => replay e next ops

theorem append (e : Provider) (s : Heap) (a b : List Action) :
    replay e s (a ++ b) = (replay e s a).bind (fun t => replay e t b) := by
  induction a generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.cons_append,replay,Option.bind_assoc]
    exact congrArg (Option.bind (move e s op)) (funext fun t => ih t)

theorem acquiredEq (e : Provider) (ok : acquired e = true) :
    acquiredHeap e = ⟨some true,some true,some true⟩ := by
  simp [acquired] at ok
  simp [acquiredHeap,ok.1.1,ok.1.2,ok.2]

theorem readLive (m : Mode) (e : Provider) :
    replay e (acquiredHeap e) (exports m e) = some (acquiredHeap e) := by
  unfold exports
  split
  · rename_i ok
    rw [acquiredEq e ok]
    split
    · split <;> rfl
    · rfl
  · rfl

theorem ownership (m : Mode) (x : Input) (e : Provider) (expanded : Bool) :
    let t := trace m x e expanded
    replay e vacant t.calls = some (if t.success then retained else vacant) := by
  rw [order]
  by_cases v : valid m x = true
  · simp only [schedule,v,if_true,append,show replay e vacant beginCalls =
        some (acquiredHeap e) from rfl,Option.bind_some,readLive]
    by_cases ok : (eligible m x e && expanded) = true
    · have got : acquired e = true := by simp [eligible] at ok; exact ok.1.1.1.2
      rw [acquiredEq e got]
      simp only [ok]
      rfl
    · simp only [Bool.eq_false_iff.mpr ok]
      rfl
  · simp [schedule,eligible,v]
    cases x.writable <;> rfl

theorem dispose (m : Mode) (x : Input) (e : Provider) (expanded : Bool) :
    let t := trace m x e expanded
    replay e vacant (t.calls ++ if t.success then [.freeKey] else []) = some vacant := by
  intro t
  rw [append,show replay e vacant t.calls = _ from ownership m x e expanded]
  cases t.success <;> rfl

theorem consumed (e : Provider) :
    move e vacant .freeKey = none ∧ move e vacant .publish = none ∧
    move e retained .expand = none ∧ move e retained .freeRaw = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms readLive
#print axioms ownership
#print axioms dispose
end LatticePost.Reference.CSource.Lifetime
