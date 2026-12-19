import RefineWriter

/-! Chain read/modify/write operations in the two signing writers. Each
    proof starts from a typed byte chunk, with no per-field postcondition
    supplied by the caller. -/
namespace LatticePost.Reference.CSource.Refine
open Typed
open Recovery (Mode)
set_option maxHeartbeats 1500000

def packing (p : Addr) (bits : Nat) : {n : Nat} → (Fin n → Nat) → Nat → Writer.Memory → Log
  | 0,_,_,_ => []
  | _+1,xs,i,mem =>
    changes p mem (Writer.plan i bits (xs 0)) ++
      packing p bits (fun j => xs j.succ) (i+1) (Writer.run 0 i bits (xs 0) mem)

variable {a u : Chunk} {t : Alloc} {p : Addr} {bits n size i : Nat}

theorem packingSafe (xs : Fin n → Nat) (typed : is_uint8_chunk a) (clean : is_uint8_chunk u)
    (ok : Bits.supported bits) (fit : (i+n)*bits ≤ 8*size) (small : 8*size < 2^32)
    (live : valid_rw t p size) :
    let ops := packing p bits xs i (line a p)
    Safe t u a ops ∧ Puts p bits xs i a (replay u a ops) := by
  induction n generalizing i a with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    have next : (i+1+n)*bits ≤ 8*size := by rwa [Nat.add_right_comm,Nat.add_assoc]
    have sub := interval (i := i) ok fit (by omega)
    have bound := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right bits (Nat.le_add_right i (n+1)))
      (Nat.lt_of_le_of_lt fit small)
    let here := changes p (line a p) (Writer.plan i bits (xs 0))
    obtain ⟨good,put,lineEq⟩ := putSafe u (xs 0) ok bound typed (subrange live _ _ sub).2.1
    have rest := ih (fun j => xs j.succ) (replayTyped clean typed here) next
    simp only [packing,safeAppend,replayAppend,← lineEq,Puts]
    exact ⟨⟨good,rest.1⟩,_,put,rest.2⟩

/-- Record both the destination read and the following write. -/
def accesses : Log → List (Bool × Addr)
  | [] => []
  | .load q _ :: rest => (false,q) :: accesses rest
  | .store q _ :: rest => (true,q) :: accesses rest
  | _ :: rest => accesses rest

theorem accessesAppend (xs ys : Log) : accesses (xs ++ ys) = accesses xs ++ accesses ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [accesses,ih]

def visit (q : Addr) := [(false,q),(true,q)]

theorem changeTrace (p : Addr) (mem : Writer.Memory) (ops : List (Nat × Nat)) :
    accesses (changes p mem ops) = (ops.map Prod.fst).flatMap fun j : Nat => visit (shift p j) := by
  induction ops generalizing mem with
  | nil => rfl
  | cons op ops ih => simp [changes,pair,accesses,ih,visit]

theorem packTrace (p : Addr) (bits i : Nat) (xs : Fin n → Nat) (mem : Writer.Memory) :
    accesses (packing p bits xs i mem) =
      (Writer.execute 0 bits xs i mem).2.flatMap fun j : Nat => visit (shift p j) := by
  induction n generalizing i mem with
  | zero => rfl
  | succ n ih =>
    rw [packing,accessesAppend,changeTrace,ih,Writer.execute]
    simp [Writer.addresses]
    rfl

theorem sameAccesses (p : Addr) (bits i : Nat) (xs ys : Fin n → Nat) (a b : Writer.Memory) :
    accesses (packing p bits xs i a) = accesses (packing p bits ys i b) := by
  rw [packTrace,packTrace,Writer.locations 0 bits i xs ys a b]

theorem destinationLive (m : Mode) (which : Area) {w : Addr}
    (live : valid_rw t w (workCells m)) :
    valid_rw t (destination m which w) (region m which).size := by
  obtain ⟨work,_,fit,_⟩ := dimensions m which
  have last := (extents m (region m which).field).2.2.2.2.1
  simp only [cells,work,Bool.false_eq_true,if_false] at last
  exact (subrange (subrange live _ _ last).2.1 _ _ fit).2.1

theorem packWorkspace (m : Mode) (which : Area) {w : Addr}
    (xs : Fin (region m which).count → Nat)
    (typed : is_uint8_chunk a) (clean : is_uint8_chunk u)
    (live : valid_rw t w (workCells m))
    (zero : ∀ j : Fin (region m which).size, a (shift (destination m which w) j.val) = 0) :
    let r := region m which
    let q := destination m which w
    let ops := packing q r.bits xs 0 (line a q)
    let last := replay u a ops
    Safe t u a ops ∧ Frame a last q r.size ∧
      view last q r.size = Wire.octets r.size (Writer.digits r.bits xs) ∧
      (∀ i : Fin r.count, fieldRead (Bits.read (view last q r.size)) i.val r.bits = xs i % 2^r.bits) ∧
      read last (atField m w r.field) r.skip = read a (atField m w r.field) r.skip := by
  obtain ⟨_,_,_,ok,eq,small⟩ := dimensions m which
  obtain ⟨safe,writes⟩ := packingSafe (i := 0) xs typed clean ok
    (by rw [Nat.zero_add,eq]; exact Nat.le_refl _) small (destinationLive m which live)
  obtain ⟨out,back,_,fr,keep,_⟩ := atWorkspace m which t w live a _ xs zero writes
  exact ⟨safe,fr,out,back,keep⟩

theorem changesExt {v w : Writer.Memory} {ops : List (Nat × Nat)}
    (eq : ∀ j ∈ ops.map Prod.fst, v j = w j) : changes p v ops = changes p w ops := by
  induction ops generalizing v w with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons,List.forall_mem_cons] at eq
    have keep (j : Nat) (h : v j = w j) :
        Writer.store 0 v op j = Writer.store 0 w op j := by simp only [Writer.store,h]
    rw [changes,changes,eq.1,keep _ eq.1,ih (fun j mem => keep j (eq.2 j mem))]

theorem packingExt {v w : Writer.Memory} {xs : Fin n → Nat} {bits size i : Nat}
    (ok : Bits.supported bits) (fit : (i+n)*bits ≤ 8*size) (small : 8*size < 2^32)
    (eq : ∀ j, j < size → v j = w j) : packing p bits xs i v = packing p bits xs i w := by
  induction n generalizing i v w with
  | zero => rfl
  | succ n ih =>
    have next : (i+1+n)*bits ≤ 8*size := by rwa [Nat.add_right_comm,Nat.add_assoc]
    have bound := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right bits (Nat.le_add_right i (n+1)))
      (Nat.lt_of_le_of_lt fit small)
    rw [packing,packing]
    refine congr (congrArg List.append (changesExt ?_)) (ih next ?_)
    · intro j mem
      have hit := (Writer.footprint ok bound (xs 0) j).mp mem
      have h := interval (i := i) ok fit (by omega)
      have pos := (Bits.widthBound ok i).1
      apply eq
      simp only [Bits.touches,start,span,Nat.succ_mul] at *
      omega
    · intro j lt
      apply Fin.ext
      rw [← Nat.zero_add j,Writer.runEq ok bound,Writer.runEq ok bound,Nat.zero_add,eq j lt]

#print axioms packingExt
#print axioms packingSafe
#print axioms sameAccesses
#print axioms packWorkspace
end LatticePost.Reference.CSource.Refine
