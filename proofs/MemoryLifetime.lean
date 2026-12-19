import MemoryObjects
import LifeSession

/-! Interpret the ownership trace with three distinct positive block
    identities. Retiring a block removes its extent. This is a logical
    allocation policy, independent of the native allocator and its wipes. -/
namespace LatticePost.Reference.CSource.Typed
open Recovery (Mode)
open Lifetime
set_option maxHeartbeats 1200000

structure Blocks where
  key : Int
  raw : Int
  work : Int
  keyPos : 0 < key
  rawPos : 0 < raw
  workPos : 0 < work
  kr : key ≠ raw
  kw : key ≠ work
  rw : raw ≠ work

def live : Work.Slot → Bool
  | .clean | .used | .partialWipe => true
  | _ => false

def alloc (m : Mode) (t : Alloc) (ids : Blocks) (h : Heap) (s : Work.Slot) : Alloc := fun b =>
  if b = ids.key then (if h.key = some true then (keyCells m : Int) else 0)
  else if b = ids.raw then (if h.raw = some true then (privateBytes m : Int) else 0)
  else if b = ids.work then (if live s then (workCells m : Int) else 0)
  else t b

theorem extentsEq (m : Mode) (t : Alloc) (ids : Blocks) (h : Heap) (s : Work.Slot) :
    let a := alloc m t ids h s
    (valid_rw a ⟨ids.key,0⟩ (keyCells m) ↔ h.key = some true) ∧
    (valid_rw a ⟨ids.raw,0⟩ (privateBytes m) ↔ h.raw = some true) ∧
    (valid_rw a ⟨ids.work,0⟩ (workCells m) ↔ live s = true) := by
  have hk : (0 : Int) < keyCells m := by cases m <;> decide
  have hr : (0 : Int) < privateBytes m := by cases m <;> decide
  have hw : (0 : Int) < workCells m := by cases m <;> decide
  simp only [valid_rw,alloc,Ne.symm ids.kr,Ne.symm ids.kw,Ne.symm ids.rw,ids.keyPos,
    ids.rawPos,ids.workPos,Int.zero_add,hk,hr,hw,if_false,if_true,true_and,true_implies,Int.le_refl]
  refine ⟨?_,?_,?_⟩ <;> split <;> simp_all <;> omega

theorem atExpansion (m : Mode) (t : Alloc) (ids : Blocks) (e : Provider)
    (before after : List Action) (result : Heap)
    (ok : replay e vacant (before ++ .expand :: after) = some result) :
    ∃ h, replay e vacant before = some h ∧
      valid_rw (alloc m t ids h .idle) ⟨ids.key,0⟩ (keyCells m) ∧
      valid_rw (alloc m t ids h .idle) ⟨ids.raw,0⟩ (privateBytes m) ∧
      separated ⟨ids.key,0⟩ (keyCells m) ⟨ids.raw,0⟩ (privateBytes m) := by
  rw [Lifetime.append] at ok
  obtain ⟨h,pre,post⟩ := Option.bind_eq_some_iff.mp ok
  rw [replay,move] at post
  split at post
  · subst h
    exact ⟨_,pre,(extentsEq ..).1.mpr rfl,(extentsEq ..).2.1.mpr rfl,
      Or.inr (Or.inr (Or.inl ids.kr))⟩
  · contradiction

theorem beforeDraw (s : Work.Slot) (past rest : List Work.Op)
    (ok : Work.audit s (past ++ .draw :: rest) = some .idle) :
    Work.audit s past = some .clean := by
  induction past generalizing s with
  | nil => cases s <;> simp [Work.audit] at ok ⊢
  | cons op ops ih =>
    cases s <;> cases op <;> simp only [List.cons_append,Work.audit] at ok ⊢ <;>
      first | contradiction | exact ih _ ok

theorem atDraw (m : Mode) (t : Alloc) (ids : Blocks) (s : Signer.State) (qs : List Session.Job)
    (past rest : List Work.Op) (hit : Session.history m s qs = past ++ .draw :: rest) :
    ∃ slot, Work.audit .idle past = some slot ∧
      valid_rw (alloc m t ids retained slot) ⟨ids.work,0⟩ (workCells m) ∧
      separated ⟨ids.key,0⟩ (keyCells m) ⟨ids.work,0⟩ (workCells m) := by
  have ok := Session.balanced m s qs
  rw [hit] at ok
  exact ⟨.clean,beforeDraw _ _ _ ok,(extentsEq ..).2.2.mpr rfl,Or.inr (Or.inr (Or.inl ids.kw))⟩

theorem disposed (m : Mode) (t : Alloc) (ids : Blocks) (x : Input) (e : Provider)
    (expanded : Bool) (s : Signer.State) (qs : List Session.Job) :
    let r := trace m x e expanded
    ∃ h slot, replay e vacant (r.calls ++ if r.success then [.freeKey] else []) = some h ∧
      Work.audit .idle (Session.history m s qs) = some slot ∧
      ∀ b, b = ids.key ∨ b = ids.raw ∨ b = ids.work →
        ∀ j, ¬ valid_rd (alloc m t ids h slot) ⟨b,j⟩ 1 := by
  refine ⟨vacant,.idle,dispose ..,Session.balanced ..,?_⟩
  intro b member j rd
  have zero : alloc m t ids vacant .idle b = 0 := by
    rcases member with rfl|rfl|rfl <;> simp [alloc,live,vacant]
  obtain ⟨_,lo,hi⟩ := rd (by decide)
  change j + 1 ≤ alloc m t ids vacant .idle b at hi
  change 0 ≤ j at lo
  omega

#print axioms extentsEq
#print axioms atExpansion
#print axioms beforeDraw
#print axioms atDraw
#print axioms disposed
end LatticePost.Reference.CSource.Typed
