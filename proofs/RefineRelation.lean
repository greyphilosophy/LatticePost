import RefineClear

/-! A second, relational account of the C effects. No transition below is
    defined by executing replay. Bulk operations use the logical contracts.
    For cleanup the parameter u records an arbitrary choice of post-bytes.
    Every choice is allowed, including retaining the original contents. -/
namespace LatticePost.Reference.CSource.Refine
open Typed
set_option maxHeartbeats 1600000

def Effect (t : Alloc) (u a b : Chunk) : Event → Prop
  | .lookup m tag i v => i = slot tag ∧ i < 34 ∧ v = Recovery.size m tag.val ∧ v < 2^16 ∧ b = a
  | .load q v => valid_rd t q 1 ∧ a q = (v.val : Int) ∧ b = a
  | .store q v => valid_rw t q 1 ∧ Frame a b q 1 ∧ b q = (v.val : Int)
  | .fill q n => Clear t a b q n
  | .copy d s n => Copy t a b d s n
  | .inspect q xs => valid_rd t q xs.length ∧ read a q xs.length = xs ∧ b = a
  | .cleanse q n => valid_rw t q n ∧ Frame a b q n ∧
      ∀ j : Fin n, b (shift q j.val) = u (shift q j.val)

variable {t : Alloc} {u a b c : Chunk} {ops : Log} {op : Event}

/-- An arbitrary typed successor satisfying the assigned range and value
    clauses agrees everywhere with the functional update. -/
theorem effectEq (typed : is_uint8_chunk a) (post : is_uint8_chunk b) :
    Effect t u a b op ↔ op.allowed t a ∧ b = op.apply u a := by
  cases op with
  | lookup | load | inspect => simp only [Effect,Event.allowed,Event.apply,and_assoc]
  | store p v =>
    constructor
    · rintro ⟨ok,frame,atP⟩
      refine ⟨ok,?_⟩
      funext q
      rcases addressCases p q 1 with sep|⟨j,rfl⟩
      · exact (frameIff.mp frame _ sep).trans (frameIff.mp (singleFrame a p v) _ sep).symm
      · rw [show j.val = 0 by omega,Int.natCast_zero,shiftZero]
        exact atP.trans (atStore a p v).symm
    · rintro ⟨live,rfl⟩
      exact ⟨live,singleFrame a p v,atStore a p v⟩
  | fill p n =>
    constructor
    · intro clear
      change Clear t a b p n at clear
      exact ⟨clear.writable,(unique post clear.frame).trans (congrArg (write a p) clear.output)⟩
    · rintro ⟨live,rfl⟩
      exact clearBytes live a
  | copy p q n =>
    constructor
    · intro copy
      change Copy t a b p q n at copy
      exact ⟨⟨copy.writable,copy.readable,copy.separate⟩,
        (unique post copy.frame).trans (congrArg (write a p) copy.output)⟩
    · rintro ⟨⟨live,src,sep⟩,rfl⟩
      exact copyBytes typed live src sep
  | cleanse p n =>
    have atCell (j : Fin n) : scrub a u p n (shift p j.val) = u (shift p j.val) := by
      simp only [scrub,shift]
      split
      · rfl
      · rename_i miss
        exact False.elim (miss ⟨trivial,by omega,by omega⟩)
    constructor
    · rintro ⟨live,fr,inside⟩
      refine ⟨live,?_⟩
      funext q
      rcases addressCases p q n with sep|⟨j,rfl⟩
      · exact (frameIff.mp fr _ sep).trans (frameIff.mp (scrubFrame a u p n) _ sep).symm
      · exact (inside j).trans (atCell j).symm
    · rintro ⟨live,rfl⟩
      exact ⟨live,scrubFrame a u p n,atCell⟩

/-- Each existential is a fresh, independently chosen intermediate chunk. -/
def Runs (t : Alloc) (u : Chunk) : Chunk → Log → Chunk → Prop
  | a,[],b => b = a
  | a,op::ops,b => ∃ mid, is_uint8_chunk mid ∧ Effect t u a mid op ∧ Runs t u mid ops b

theorem runsEq (typed : is_uint8_chunk a) (clean : is_uint8_chunk u) :
    Runs t u a ops b ↔ Safe t u a ops ∧ b = replay u a ops := by
  induction ops generalizing a with
  | nil => simp only [Runs,Safe,true_and,replay,List.foldl_nil]
  | cons op ops ih =>
    have next := stepTyped clean typed op
    rw [Runs,Safe]
    constructor
    · rintro ⟨mid,good,rel,tail⟩
      obtain ⟨ok,rfl⟩ := (effectEq typed good).mp rel
      obtain ⟨safe,out⟩ := (ih next).mp tail
      exact ⟨⟨ok,safe⟩,out⟩
    · rintro ⟨⟨ok,safe⟩,out⟩
      exact ⟨_,next,(effectEq typed next).mpr ⟨ok,rfl⟩,(ih next).mpr ⟨safe,out⟩⟩

/-- Existence and uniqueness, including a split inside a shared byte or
    between the last write and a failed carry check. -/
theorem prefixEq (typed : is_uint8_chunk a) (clean : is_uint8_chunk u)
    (ok : Safe t u a ops) (pre rest : Log) (cut : ops = pre ++ rest) (b : Chunk) :
    Runs t u a pre b ↔ b = replay u a pre := by
  rw [runsEq typed clean,and_iff_right (safeAppend.mp (cut ▸ ok)).1]

#print axioms effectEq
#print axioms runsEq
#print axioms prefixEq
end LatticePost.Reference.CSource.Refine
