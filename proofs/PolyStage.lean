import PolySchedule

/-! One in-place stage. After k pairs, precisely the coefficients of rank
    less than k have the new value. In particular both loads for pair k
    still see the original polynomial. -/
namespace LatticePost.Reference.CSource.Polynomial
open Transform
open scoped Lean.Grind

def pair (back : Bool) (w m k x y : Nat) :=
  let t := read rootTable (slot back w m k)
  if back then inversePair t x y else forwardPair t x y

def step (back : Bool) (w m k : Nat) (a : Array Nat) :=
  let l := pos w k
  let v := pair back w m k (read a l) (read a (l+w))
  (a.setIfInBounds l v.1).setIfInBounds (l+w) v.2

def pass (back : Bool) (w m : Nat) (a : Array Nat) : Nat → Array Nat
  | 0 => a
  | k+1 => step back w m k (pass back w m a k)

def Models (a : Array Nat) (p : NTT.Buffer) : Prop :=
  a.size = 256 ∧ ∀ i, i < 256 → read a i = (p i).val

def stage (back : Bool) (w : Nat) (p : NTT.Buffer) :=
  if back then NTT.backward w p else NTT.forward w p

theorem passSize (back : Bool) (w m : Nat) (a : Array Nat) (k : Nat) :
    (pass back w m a k).size = a.size := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pass,step,Array.size_setIfInBounds,ih]

theorem readStep (back : Bool) (w m k : Nat) (a : Array Nat) (i : Nat)
    (fit : pos w k + w < a.size) :
    let l := pos w k
    let v := pair back w m k (read a l) (read a (l+w))
    read (step back w m k a) i =
      if l+w = i then v.2 else if l = i then v.1 else read a i := by
  simp only [read,step,Array.getElem?_setIfInBounds,Array.size_setIfInBounds,
    if_pos fit,if_pos (show pos w k < a.size by omega)]
  split <;> simp_all only [Option.getD_some]
  split <;> rfl

theorem atRank (back : Bool) {w i : Nat} (good : w ∈ NTT.stages) (hi : i < 256)
    (p : NTT.Buffer) :
    let k := rank w i
    let l := pos w k
    let v := pair back w (cursor back w) k (p l).val (p (l+w)).val
    (if l+w = i then v.2 else v.1) = (stage back w p i).val := by
  obtain ⟨d,hw⟩ := NTT.valid good
  have geo : rank w i < 128 ∧ pos w (rank w i) = NTT.left w i ∧
      rank w i / w = NTT.group w i := hw ▸ geometry d ⟨i,hi⟩
  have layout : NTT.layout w i := hw ▸ NTT.stageShape d ⟨i,hi⟩
  have bound : slot back w (cursor back w) (rank w i) < 256 := by
    subst w
    have h := addresses d ⟨_,geo.1⟩
    cases back
    · exact h.2.2.2.1
    · exact h.2.2.2.2
  have start : cursor false w + 1 = 128/w := hw ▸ (blocks d).2.2.2
  have posW : 0 < w := hw ▸ (blocks d).1
  have nz := nonzero ⟨_,bound⟩
  dsimp only at nz ⊢
  rw [geo.2.1,pair,rootEq _ bound]
  have loc := layout.2.1
  cases back
  · simp only [Bool.false_eq_true,if_false,forwardPairEq,stage,NTT.forward,NTT.factor,
      NTT.twiddle,slot,start,geo.2.2]
    by_cases h : NTT.firstHalf w i
    · rw [if_pos h] at loc
      rw [if_neg (by omega),if_pos h,Fin.mul_comm]
    · rw [if_neg h] at loc
      rw [if_pos loc,if_neg h]
      apply congrArg Fin.val
      grind -cutsat
  · simp only [if_true,inversePairEq _ _ _ nz]
    simp only [if_true,stage,NTT.backward,NTT.reciprocal,
      slot,cursor,geo.2.2]
    by_cases h : NTT.firstHalf w i
    · rw [if_pos h] at loc
      rw [if_neg (by omega),if_pos h]
    · rw [if_neg h] at loc
      rw [if_pos loc,if_neg h]

theorem prefixEq (back : Bool) {w : Nat} (good : w ∈ NTT.stages)
    {a : Array Nat} {p : NTT.Buffer} (h : Models a p) (n : Nat) (hn : n ≤ 128) :
    ∀ i, i < 256 → read (pass back w (cursor back w) a n) i =
      if rank w i < n then (stage back w p i).val else (p i).val := by
  obtain ⟨d,rfl⟩ := NTT.valid good
  let w := 2^d.val
  induction n with
  | zero =>
    intro i hi
    rw [if_neg (by omega)]
    exact h.2 i hi
  | succ k ih =>
    intro i hi
    let l := pos w k
    have adr := addresses d ⟨k,hn⟩
    have fit : l+w < 256 := adr.1
    have left : rank w l = k := adr.2.1
    have right : rank w (l+w) = k := adr.2.2.1
    have prior := ih (by omega)
    have x := prior l (Nat.lt_of_le_of_lt (Nat.le_add_right ..) fit)
    have y := prior (l+w) fit
    rw [if_neg (by rw [left]; omega)] at x
    rw [if_neg (by rw [right]; omega)] at y
    rw [pass,readStep _ _ _ _ _ _ (by rw [passSize,h.1]; exact fit)]
    by_cases e : rank w i = k
    · rw [x,y,if_pos (show rank w i < k+1 by omega)]
      have loc := (NTT.stageShape d ⟨i,hi⟩).2.1
      have eq : pos w k = NTT.left w i := e ▸ (geometry d ⟨i,hi⟩).2.1
      have both : pos w k + w = i ∨ pos w k = i := by
        rw [eq]
        split at loc
        · exact Or.inr loc
        · exact Or.inl loc
      have value := atRank back good hi p
      dsimp only at value
      rw [show rank (2^d.val) i = k from e] at value
      rw [← value]
      rcases both with eq | eq
      · rw [if_pos eq,if_pos eq]
      · rw [if_pos eq]
    · have nl : l ≠ i := fun same => e (same ▸ left)
      have nr : l+w ≠ i := fun same => e (same ▸ right)
      rw [if_neg nr,if_neg nl,prior i hi]
      by_cases past : rank w i < k
      · rw [if_pos past,if_pos (Nat.lt_succ_of_lt past)]
      · have later : ¬ rank w i < k+1 := by omega
        rw [if_neg past,if_neg later]

theorem passEq (back : Bool) {w : Nat} (good : w ∈ NTT.stages)
    {a : Array Nat} {p : NTT.Buffer} (h : Models a p) :
    Models (pass back w (cursor back w) a 128) (stage back w p) := by
  refine ⟨(passSize ..).trans h.1,fun i hi => ?_⟩
  obtain ⟨d,rfl⟩ := NTT.valid good
  rw [prefixEq back good h _ (by decide) i hi,if_pos (geometry d ⟨i,hi⟩).1]

#print axioms passEq
end LatticePost.Reference.CSource.Polynomial
