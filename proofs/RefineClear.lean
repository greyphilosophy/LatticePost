import RefinePacking

/-! The commitment writer begins with memset. The response writer starts
    by clearing the entire suffix one byte at a time, including hint space. -/
namespace LatticePost.Reference.CSource.Refine
open Typed
open Recovery (Mode zeros)
set_option maxHeartbeats 1500000

def zeroStores : Addr → Nat → Log
  | _,0 => []
  | p,n+1 => .store p 0 :: zeroStores (shift p 1) n

variable {t : Alloc} {p : Addr} {n : Nat} {a u : Chunk}

theorem storesClear (live : valid_rw t p n) (u a : Chunk) :
    let ops := zeroStores p n
    Safe t u a ops ∧ Clear t a (replay u a ops) p n := by
  induction n generalizing p a with
  | zero =>
    exact ⟨trivial,live,reflFrame a p 0,fun i lo hi => by omega⟩
  | succ n ih =>
    let next := write a p [0]
    let q := shift p 1
    let last := replay u next (zeroStores q n)
    have head := (startRange live (k := 1) (by omega)).1
    obtain ⟨ok,post⟩ := ih (subrange live 1 n (by omega)).2.1 next
    have fr : Frame a last p (n+1) := transFrame
      (prefixFrame (singleFrame a p 0) (by omega)) (subFrame (j := 1) post.frame (by omega))
    refine ⟨⟨head,ok⟩,live,fr,?_⟩
    intro i lo hi
    change last (shift p i) = 0
    by_cases zero : i = 0
    · rw [zero,shiftZero]
      exact (frameIff.mp post.frame p (headSep p n)).trans (atStore a p 0)
    · have eq := post.zero (i-1) (by omega) (by omega)
      rwa [shiftShift,show (1 : Nat) + (i-1) = (i : Int) by omega] at eq

def clearCount (m : Mode) (which : Area) : Nat :=
  match which with
  | .response => (Recovery.layout m).signatureBytes - (Recovery.layout m).seed
  | .commitment => (region m .commitment).size

def initOps (m : Mode) (which : Area) (p : Addr) : Log :=
  match which with
  | .response => zeroStores p (clearCount m .response)
  | .commitment => [.fill p (clearCount m .commitment)]

theorem clearBounds (m : Mode) (which : Area) :
    let r := region m which
    r.size ≤ clearCount m which ∧ r.skip + clearCount m which = (member m r.field).count := by
  cases m <;> cases which <;> decide

theorem initSafe (m : Mode) (which : Area) {w : Addr}
    (live : valid_rw t w (workCells m)) (u a : Chunk) :
    let q := destination m which w
    let ops := initOps m which q
    Safe t u a ops ∧ Clear t a (replay u a ops) q (clearCount m which) := by
  have last := (extents m (region m which).field).2.2.2.2.1
  simp only [cells,(dimensions m which).1,Bool.false_eq_true,if_false] at last
  have range : valid_rw t (destination m which w) (clearCount m which) :=
    (subrange (subrange live _ _ last).2.1 _ _ (Nat.le_of_eq (clearBounds m which).2)).2.1
  cases which
  · exact storesClear range u a
  · exact ⟨⟨range,trivial⟩,clearBytes range a⟩

def writerOps (m : Mode) (which : Area) (w : Addr) (xs : Fin (region m which).count → Nat) :=
  let q := destination m which w
  initOps m which q ++ packing q (region m which).bits xs 0 (fun _ => 0)

theorem writerRefines (m : Mode) (which : Area) {w : Addr}
    (xs : Fin (region m which).count → Nat) (typed : is_uint8_chunk a) (clean : is_uint8_chunk u)
    (live : valid_rw t w (workCells m)) :
    let r := region m which
    let q := destination m which w
    let ops := writerOps m which w xs
    let last := replay u a ops
    Safe t u a ops ∧ Frame a last q (clearCount m which) ∧
      view last q r.size = Wire.octets r.size (Writer.digits r.bits xs) ∧
      (∀ i : Fin r.count, fieldRead (Bits.read (view last q r.size)) i.val r.bits = xs i % 2^r.bits) ∧
      read last (atField m w r.field) r.skip = read a (atField m w r.field) r.skip := by
  let r := region m which
  let q := destination m which w
  let start := replay u a (initOps m which q)
  obtain ⟨safe,initial⟩ := initSafe m which live u a
  have small := (clearBounds m which).1
  have zero : ∀ j : Fin (region m which).size, start (shift q j.val) = 0 :=
    fun j => initial.zero j.val (by omega) (by omega)
  have writes := packWorkspace m which xs (replayTyped clean typed (initOps m which q))
    clean live zero
  have z : ∀ j, j < r.size → line start q j = 0 := by
    intro j hj
    simp only [line,byte,zero ⟨j,hj⟩]
    rfl
  have same : packing q r.bits xs 0 (line start q) = packing q r.bits xs 0 (fun _ => 0) := by
    exact packingExt (dimensions m which).2.2.2.1
      (by rw [Nat.zero_add]; exact Nat.le_of_eq (dimensions m which).2.2.2.2.1)
      (dimensions m which).2.2.2.2.2 z
  dsimp only at writes
  rw [same] at writes
  obtain ⟨ok,fr,out,back,keep⟩ := writes
  simp only [writerOps,replayAppend,safeAppend]
  exact ⟨⟨safe,ok⟩,transFrame initial.frame (prefixFrame fr small),out,back,
    keep.trans (initial.frame.preserve (adjacent _ _ _))⟩

#print axioms storesClear
#print axioms initSafe
#print axioms writerRefines
end LatticePost.Reference.CSource.Refine
