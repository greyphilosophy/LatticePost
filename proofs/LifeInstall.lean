import LifeOwn
import CallerIssue

/-! Supply the provider buffers to the verified loader. The provider
    controls the replies and reported sizes. A successful expansion also
    requires the actual sizes and all XOF calls used during setup. -/
namespace LatticePost.Reference.CSource.Lifetime
open Recovery (Mode Buffer zeros)
open Seeded (Bytes)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

structure Handle (α : Type) where
  pk : Buffer
  left : Nat
  state : α

structure Result (α : Type) where
  handle : Option (Handle α)
  out : Option Buffer
  calls : List Action

variable {α : Type}

def construct (m : Mode) (x : Input) (e : Provider) (pk : Buffer)
    (hashes : Bool) (load : Option α) : Result α :=
  let t := trace m x e (hashes && load.isSome)
  let s := memory x pk t.calls
  let key := if t.success then load.map (Handle.mk pk s.left) else none
  ⟨key,s.out,t.calls⟩

theorem constructEq (m : Mode) (x : Input) (e : Provider) (pk : Buffer)
    (hashes : Bool) (load : Option α) :
    construct m x e pk hashes load =
      let ok := eligible m x e && hashes && load.isSome
      ⟨if ok then load.map (Handle.mk pk x.budget) else none,
        if ok then some pk else if x.writable then some (zeros x.len) else none,
        schedule m x e ok⟩ := by
  simp only [construct]
  rw [memoryEq,order]
  simp only [Bool.and_assoc]
  split <;> rfl

theorem returned (m : Mode) (x : Input) (e : Provider) (pk : Buffer)
    (hashes : Bool) (load : Option α) (k : Handle α) :
    (construct m x e pk hashes load).handle = some k ↔
      eligible m x e = true ∧ hashes = true ∧ load = some k.state ∧
      k.pk = pk ∧ k.left = x.budget := by
  rw [constructEq]
  obtain ⟨pub,left,s⟩ := k
  cases load with
  | none => simp
  | some a =>
    simp only [Option.isSome_some,Bool.and_true,Option.map_some]
    split
    · rename_i ok
      obtain ⟨h,rfl⟩ := Bool.and_eq_true _ _ |>.mp ok
      simp [h,eq_comm,and_comm,and_assoc]
    · rename_i no
      simp only [Bool.and_eq_true] at no
      simp
      exact fun a b => False.elim (no ⟨a,b⟩)

theorem failure (m : Mode) (x : Input) (e : Provider) (pk : Buffer)
    (hashes : Bool) (load : Option α) (miss : (construct m x e pk hashes load).handle = none) :
    let r := construct m x e pk hashes load
    r.out = (if x.writable then some (zeros x.len) else none) ∧
      replay e vacant r.calls = some vacant := by
  have h := ownership m x e (hashes && load.isSome)
  simp only [construct] at miss ⊢
  rw [memoryEq]
  have bad : (trace m x e (hashes && load.isSome)).success = false := by
    cases ok : (trace m x e (hashes && load.isSome)).success with
    | false => rfl
    | true =>
      cases load with
      | none => simp [order] at ok
      | some s => rw [ok] at miss; contradiction
  simp only [bad,Bool.false_eq_true,if_false] at h ⊢
  exact ⟨trivial,h⟩

theorem success (m : Mode) (x : Input) (e : Provider) (pk : Buffer)
    (hashes : Bool) (load : Option α) (k : Handle α)
    (ok : (construct m x e pk hashes load).handle = some k) :
    let r := construct m x e pk hashes load
    r.out = some k.pk ∧ k.left = x.budget ∧ 0 < k.left ∧
      replay e vacant r.calls = some retained ∧
      replay e vacant (r.calls ++ [.freeKey]) = some vacant := by
  obtain ⟨permit,h,l,p,b⟩ := (returned ..).mp ok
  have passed : (trace m x e (hashes && load.isSome)).success = true := by
    simp [order,permit,h,l]
  have positive : x.budget ≠ 0 := by
    simp [eligible,valid] at permit
    exact permit.1.1.1.1.2
  have a := ownership m x e (hashes && load.isSome)
  have d := dispose m x e (hashes && load.isSome)
  simp only [construct]
  rw [memoryEq]
  simp only [passed,if_true] at a d ⊢
  exact ⟨congrArg some p.symm,b,by omega,a,d⟩

def create44 (x : Input) (e : Provider) (src : Wire.Source) (raw pk : Buffer) (hashes : Bool) :=
  construct .small x e pk hashes (Expansion.setup44 src raw pk)

def create65 (x : Input) (e : Provider) (src : Wire.Source) (raw pk : Buffer) (hashes : Bool) :=
  construct .large x e pk hashes (Expansion.setup65 src raw pk)

theorem installed44 (x : Input) (e : Provider) (src : Wire.Source) (raw pk : Buffer)
    (hashes : Bool) (k : Handle Expansion.State44)
    (ok : (create44 x e src raw pk hashes).handle = some k)
    (i : Wire.ProfileId) (msg : Bytes (Codec44.capacity i)) :
    Caller.Correct .small i msg k.pk (Expansion.run44 src k.state i msg)
      (fun sig => ∀ j, 248 ≤ j → Sign44.strictOrdinary k.state.a k.pk src j
        (Sign44.framed i msg,sig)) := by
  obtain ⟨_,_,load,pub,_⟩ := (returned ..).mp ok
  rw [pub]
  exact Caller.correct44 src raw pk _ i msg load

theorem installed65 (x : Input) (e : Provider) (src : Wire.Source) (raw pk : Buffer)
    (hashes : Bool) (k : Handle Expansion.State65)
    (ok : (create65 x e src raw pk hashes).handle = some k) (p : Wire.Payload) :
    Caller.Correct .large p.idx p.data k.pk (Expansion.run65 src k.state p)
      (fun sig => ∀ j, 248 ≤ j → Reference.Mode65.strictOrdinary k.state.a k.pk
        (Key.Import65.topBytes k.pk) src j (Wire.framed p) sig) := by
  obtain ⟨_,_,load,pub,_⟩ := (returned ..).mp ok
  rw [pub]
  exact Caller.correct65 src raw pk _ p load

#print axioms returned
#print axioms failure
#print axioms success
#print axioms installed44
#print axioms installed65
end LatticePost.Reference.CSource.Lifetime
