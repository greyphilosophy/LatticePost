import RefineField

/-! One left-to-right carry pass through the message in the actual byte
    chunk. Later loads see all earlier stores. -/
namespace LatticePost.Reference.CSource.Refine
open Typed
open Stream (Byte)
open Seeded (Bytes)
open Recovery (bytes update)
set_option maxHeartbeats 1200000

def pass (k : Nat) : {n : Nat} → Addr → Bytes n → Nat → Log
  | 0,_,_,_ => []
  | _+1,p,xs,c =>
    let q := update c k (xs 0).val
    pair p (xs 0) (Fin.ofNat 256 q.1) ++ pass k (shift p 1) (Radix.tail xs) q.2

variable {n : Nat} {p : Addr} {a b : Chunk} {t : Alloc}

theorem passLength (k : Nat) (xs : Bytes n) (c : Nat) : (pass k p xs c).length = 2*n := by
  induction n generalizing p c with
  | zero => rfl
  | succ n ih => simp only [pass,List.length_append,pair,List.length_cons,List.length_nil,ih]; omega

theorem consView (a : Chunk) (p : Addr) (n : Nat) :
    view a p (n+1) = Radix.cons (byte a p) (view a (shift p 1) n) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [view,line,Radix.cons]
  | succ j =>
    change byte a (shift p ((j.val+1 : Nat) : Int)) = byte a (shift (shift p 1) j.val)
    rw [shiftShift,Int.natCast_add,Int.natCast_one,Int.add_comm]

theorem tailView (a : Chunk) (p : Addr) (n : Nat) :
    Radix.tail (view a p (n+1)) = view a (shift p 1) n := by
  rw [consView]
  funext i
  rfl

theorem preserveView {q : Addr} {k : Nat} (fr : Frame a b p n)
    (sep : separated q k p n) : view b q k = view a q k := by
  funext i
  exact congrArg (fun x : Int => Fin.ofNat 256 x.toNat)
    (frameIff.mp fr _ (disjoint sep (i := i.val) (k := 1) i.isLt))

theorem headSep (p : Addr) (n : Nat) : separated p 1 (shift p 1) n :=
  Or.inr (Or.inr (Or.inr (Or.inr (Int.le_refl _))))

theorem passSafe (k c : Nat) (clean : Chunk) (typed : is_uint8_chunk a)
    (live : valid_rw t p n) :
    let xs := view a p n
    let log := pass k p xs c
    let last := replay clean a log
    Safe t clean a log ∧ Frame a last p n ∧ view last p n = (bytes k xs c).1 := by
  induction n generalizing p a c with
  | zero => exact ⟨trivial,reflFrame a p 0,by funext j; exact Fin.elim0 j⟩
  | succ n ih =>
    let v := view a p (n+1) 0
    let y := update c k v.val
    let next := write a p [Fin.ofNat 256 y.1]
    let q := shift p 1
    let rest := pass k q (view next q n) y.2
    let last := replay clean next rest
    have head := (subrange live 0 1 (by omega)).2
    simp only [Int.natCast_zero,shiftZero,Int.natCast_one] at head
    have eq : a p = v.val := by simpa [v,view,line] using (exactByte typed p).symm
    have fr : Frame a next p 1 := singleFrame a p _
    have tail : Radix.tail (view a p (n+1)) = view next q n :=
      (tailView ..).trans (preserveView fr (flip (headSep p n))).symm
    have tailLive : valid_rw t q n := (subrange live 1 n (by omega)).2.1
    obtain ⟨safe,frame,out⟩ := ih y.2 (writeTyped typed _ _) tailLive
    have unchanged : last p = next p := frameIff.mp frame p (headSep p n)
    have full : Frame a last p (n+1) := by
      have first : Frame a next p (n+1) := by
        refine frameIff.mpr fun x sep => frameIff.mp fr x ?_
        unfold separated at *
        omega
      exact transFrame first (subFrame (j := 1) frame (by omega))
    simp only [pass,bytes,tail]
    change Safe t clean a (pair p v (Fin.ofNat 256 y.1) ++ rest) ∧ Frame a last p (n+1) ∧
      view last p (n+1) = Radix.cons (Fin.ofNat 256 y.1) (bytes k (view next q n) y.2).1
    refine ⟨⟨⟨head.2,eq⟩,head.1,safe⟩,full,?_⟩
    rw [consView,← out]
    have byteEq : byte last p = Fin.ofNat 256 y.1 := by
      unfold byte
      rw [unchanged,show next p = _ from atStore a p (Fin.ofNat 256 y.1)]
      exact Fin.ext (Nat.mod_eq_of_lt (Fin.ofNat 256 y.1).isLt)
    rw [byteEq]

#print axioms passLength
#print axioms passSafe
end LatticePost.Reference.CSource.Refine
