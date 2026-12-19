import StreamMask

/-! A setup succeeds only when every polynomial fills. In this case
    no output depends on any padding supplied to Stream.complete. -/
namespace LatticePost.Reference.Setup
open PointMass (Tuple)
open Stream Seeded
open Classical
noncomputable section
variable {w q n p : Nat}

def full (c : Codec w q) (t : Batch p n w) := ∀ i, enough c 256 (t i)

def load (c : Codec w q) (t : Batch p n w) (a : Tuple (256*p) q) :=
  if full c t then some (complete c t a) else none

theorem loaded (c : Codec w q) (t : Batch p n w) (a b : Tuple (256*p) q) :
    load c t a = some b ↔ full c t ∧ ∀ i,
      List.ofFn (chunks b i) = (((asList (t i)).val.filterMap c.read).take 256) := by
  rw [load]
  split
  · rename_i ok
    have h (i : Fin p) :
        List.ofFn (chunks (complete c t a) i) =
          (((asList (t i)).val.filterMap c.read).take 256) := by
      rw [complete,chunksFlat]
      exact collected _ _ _ (ok i)
    constructor
    · rintro e
      cases e
      exact ⟨ok,h⟩
    · rintro ⟨_,eq⟩
      apply congrArg some
      have hh : chunks (complete c t a) = chunks b := by
        funext i j
        have he := (h i).trans (eq i).symm
        have look := congrArg (fun xs => xs[j.val]?) he
        simpa only [List.getElem?_ofFn,dif_pos j.isLt,Option.some.injEq] using look
      simpa only [flatChunks] using congrArg flatten hh
  · rename_i notFull
    exact ⟨fun e => (nomatch e),fun h => False.elim (notFull h.1)⟩

theorem padding (c : Codec w q) (t : Batch p n w) (a b : Tuple (256*p) q) :
    load c t a = load c t b := by
  cases e : load c t b with
  | some y => exact (loaded c t a y).mpr ((loaded _ _ _ _).mp e)
  | none =>
    unfold load at *
    split at e
    · cases e
    · rename_i h; rw [if_neg h]

#print axioms loaded
#print axioms padding
end
end LatticePost.Reference.Setup
