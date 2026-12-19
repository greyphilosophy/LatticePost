import MemoryObjects
import WriterContract

/-! Lift put_field's contract from the assigned WP address interval to
    the existing writer proof. Padding, other objects and prior fields
    sharing a byte are retained. -/
namespace LatticePost.Reference.CSource.Typed
open CValue
open Recovery (Mode layout)
set_option maxHeartbeats 1200000

def start (i bits : Nat) := i*bits/8
def span (i bits : Nat) := ((i+1)*bits-1)/8 + 1 - start i bits

def Put (p : Addr) (bits i v : Nat) (a b : Chunk) : Prop :=
  let off := narrow (i*bits)
  let j := off/8
  let skip := off &&& 7
  let word := narrow ((v &&& sub32 (narrow (1 <<< bits)) 1) <<< skip)
  Frame a b (shift p (start i bits)) (span i bits) ∧
  line b p j = Writer.merge (line a p j) word ∧
  (add32 skip bits > 8 → line b p (j+1) = Writer.merge (line a p (j+1)) (word >>> 8)) ∧
  (add32 skip bits > 16 → line b p (j+2) = Writer.merge (line a p (j+2)) (word >>> 16))

def Puts (p : Addr) (bits : Nat) : {n : Nat} → (Fin n → Nat) → Nat → Chunk → Chunk → Prop
  | 0, _, _, a, b => b = a
  | _+1, xs, i, a, b =>
    ∃ mid, Put p bits i (xs 0) a mid ∧ Puts p bits (fun j => xs j.succ) (i+1) mid b

theorem Put.post {p : Addr} {bits i v : Nat} {a b : Chunk} (h : Put p bits i v a b) :
    Writer.post 0 i bits v (line a p) (line b p) := by
  obtain ⟨fr,eq⟩ := h
  simp only [Writer.post,Nat.zero_add]
  refine ⟨fun k miss => ?_,eq⟩
  apply congrArg (fun x : Int => Fin.ofNat 256 x.toNat)
  apply frameIff.mp fr
  simp only [shift,separated,start,span] at *
  omega

theorem interval {bits i n b : Nat} (ok : Bits.supported bits)
    (fit : n*bits ≤ 8*b) (lt : i < n) : start i bits + span i bits ≤ b := by
  have le := Nat.le_trans (Nat.mul_le_mul_right bits lt) fit
  have pos := (Bits.widthBound ok i).1
  rw [Nat.succ_mul] at le
  unfold span start
  rw [Nat.succ_mul]
  omega

theorem Puts.project {bits i n size : Nat} {p : Addr} {xs : Fin n → Nat} {a b : Chunk}
    (ok : Bits.supported bits) (fit : (i+n)*bits ≤ 8*size) (h : Puts p bits xs i a b) :
    Writer.steps 0 bits xs i (line a p) (line b p) ∧ Frame a b p size := by
  induction n generalizing i a with
  | zero =>
    change b = a at h
    subst b
    exact ⟨rfl,frameIff.mpr fun _ _ => rfl⟩
  | succ n ih =>
    rw [Puts] at h
    obtain ⟨mid,first,rest⟩ := h
    have next : (i+1+n)*bits ≤ 8*size := by rwa [Nat.add_right_comm,Nat.add_assoc]
    obtain ⟨steps,fr⟩ := ih next rest
    have bound := interval (i := i) ok fit (by omega)
    refine ⟨⟨line mid p,first.post,steps⟩,frameIff.mpr ?_⟩
    intro q outside
    exact (frameIff.mp fr q outside).trans
      (frameIff.mp first.1 q (flip (disjoint (flip outside) bound)))

theorem packed {t : Alloc} {bits n size : Nat} {p : Addr} {xs : Fin n → Nat} {z b : Chunk}
    (ok : Bits.supported bits) (fit : n*bits ≤ 8*size) (small : 8*size < 2^32)
    (live : valid_rw t p size) (zeroed : ∀ j : Fin size, z (shift p j.val) = 0)
    (h : Puts p bits xs 0 z b) :
    view b p size = Wire.octets size (Writer.digits bits xs) ∧
    (∀ i : Fin n, fieldRead (Bits.read (view b p size)) i.val bits = xs i % 2^bits) ∧
    (∀ i : Fin n, valid_rw t (shift p (start i.val bits)) (span i.val bits)) ∧
    Frame z b p size := by
  obtain ⟨steps,fr⟩ := Puts.project (size := size) ok (by rwa [Nat.zero_add]) h
  have zero : Writer.cleared 0 size (line z p) := by
    intro j
    simp only [Nat.zero_add,line,byte,zeroed j]
    rfl
  have slice : Writer.slice 0 size (line b p) = view b p size := by
    funext j
    simp [Writer.slice,view]
  obtain ⟨pack,readback,_⟩ := Writer.contractPack ok fit small zero steps
  rw [slice] at pack readback
  exact ⟨pack,readback,fun i => (subrange live _ _ (interval ok fit i.isLt)).2.1,
    fr⟩

/-- Addresses include the object identity and the member displacement.
    Repeated visits to the same byte remain visible. -/
def addresses {n : Nat} (p : Addr) (bits : Nat) (xs : Fin n → Nat) (a : Chunk) :=
  (Writer.execute 0 bits xs 0 (line a p)).2.map fun j : Nat => shift p j

theorem paired {n : Nat} (p : Addr) (bits : Nat) (xs ys : Fin n → Nat) (a b : Chunk) :
    addresses p bits xs a = addresses p bits ys b := by
  unfold addresses
  rw [Writer.locations 0 bits 0 xs ys (line a p) (line b p)]

#print axioms Put.post
#print axioms Puts.project
#print axioms packed
#print axioms paired
end LatticePost.Reference.CSource.Typed
