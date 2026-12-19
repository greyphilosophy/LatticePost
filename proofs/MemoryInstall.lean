import MemoryVectors
import MemoryUpdate
import LifeInstall

/-! Place the computed arrays into the WP chunks. This models final
    assignments, not a claim that intermediate stores occur in this order. -/
namespace LatticePost.Reference.CSource.Typed
open Recovery (Mode layout Buffer)
open Seeded (Bytes)
open Expansion (State)
open PointMass (Tuple)
open Transform (Index)
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

structure Image where
  u8 : Chunk
  u32 : Chunk
  u64 : Chunk

variable {n l k : Nat}
abbrev Data (n l k : Nat) := State (Tuple n 8380417) l k

def roots (j : Index) := Polynomial.read Polynomial.rootTable j.val

def storeWords (m : Mode) (p : Addr) (a : Chunk) (s : Data n l k) :=
  let r := place a (atField m p .key_root) roots
  let mat := place r (atField m p .key_a) (fun j => (s.a j).val)
  let first := place mat (atField m p .key_s1) (Polynomial.flat s.vectors.first)
  let second := place first (atField m p .key_s2) (Polynomial.flat s.vectors.second)
  place second (atField m p .key_t0) (Polynomial.flat s.vectors.tail)

def storeKey (m : Mode) (p : Addr) (a : Image) (s : Data n l k) (pk : Buffer) (left : Nat) : Image :=
  let b := write a.u8 (atField m p .key_pk) pk
  ⟨write b (atField m p .key_tr) (List.ofFn s.tr),storeWords m p a.u32 s,
   place a.u64 (atField m p .key_left) (fun _ : Fin 1 => left)⟩

def state (m : Mode) (p : Addr) (b : Image) (n l k : Nat) : Data n l k :=
  ⟨loadMatrix m p b.u32 n,view b.u8 (atField m p .key_tr) 64,vectors m p b.u32 l k⟩

def firstBytes (m : Mode) (p : Addr) (b : Image) :=
  read b.u8 (atField m p .key_pk) (layout m).publicBytes

def allowance (m : Mode) (p : Addr) (b : Image) := fetch m p b.u64 .key_left 0

def Shape (m : Mode) (n l k : Nat) :=
  (member m .key_root).count = 256 ∧ (member m .key_a).count = n ∧
  (member m .key_s1).count = l*256 ∧ (member m .key_s2).count = k*256 ∧
  (member m .key_t0).count = k*256 ∧ (member m .key_tr).count = 64

theorem builds : Shape .small 4096 4 4 ∧ Shape .large 7680 5 6 := by unfold Shape; decide

theorem wordReadback {m : Mode} (p : Addr) (a : Chunk) (s : Data n l k)
    (shape : Shape m n l k) :
    let b := storeWords m p a s
    (∀ i : Index, fetch m p b .key_root i.val = (NTT.table i.val).val) ∧
    loadMatrix m p b n = s.a ∧ vectors m p b l k = s.vectors := by
  obtain ⟨r,mat,u,v,w,_⟩ := shape
  let b := storeWords m p a s
  have h₁ : Has m p b .key_root roots := by
    unfold b storeWords
    refine Has.keep ?_ _ w rfl (by decide)
    refine Has.keep ?_ _ v rfl (by decide)
    refine Has.keep ?_ _ u rfl (by decide)
    refine Has.keep ?_ _ mat rfl (by decide)
    exact inserted _ _ _ r
  have h₂ : Has m p b .key_a (fun i => (s.a i).val) := by
    unfold b storeWords
    refine Has.keep ?_ _ w rfl (by decide)
    refine Has.keep ?_ _ v rfl (by decide)
    refine Has.keep ?_ _ u rfl (by decide)
    exact inserted _ _ _ mat
  have h₃ : Has m p b .key_s1 (Polynomial.flat s.vectors.first) := by
    unfold b storeWords
    refine Has.keep ?_ _ w rfl (by decide)
    refine Has.keep ?_ _ v rfl (by decide)
    exact inserted _ _ _ u
  have h₄ : Has m p b .key_s2 (Polynomial.flat s.vectors.second) := by
    unfold b storeWords
    refine Has.keep ?_ _ w rfl (by decide)
    exact inserted _ _ _ v
  have h₅ : Has m p b .key_t0 (Polynomial.flat s.vectors.tail) := inserted _ _ _ w
  refine ⟨fun i => (h₁.get i).trans (Polynomial.rootEq _ i.isLt),matrixEq h₂,?_⟩
  change vectors m p b l k = s.vectors
  simp only [vectors]
  rw [unflatten h₃,unflatten h₄,unflatten h₅]

theorem readback {m : Mode} (p : Addr) (a : Image) (s : Data n l k)
    (pk : Buffer) (left : Nat) (shape : Shape m n l k) (size : pk.length = (layout m).publicBytes) :
    let b := storeKey m p a s pk left
    firstBytes m p b = pk ∧ allowance m p b = left ∧ state m p b n l k = s := by
  have tr := shape.2.2.2.2.2
  obtain ⟨_,mat,vec⟩ := wordReadback p a.u32 s shape
  let key := write a.u8 (atField m p .key_pk) pk
  have apart := (separate m p .key_pk .key_tr rfl (by decide)).1
  rw [(parameters m).1,tr] at apart
  have fr := writeFrame key (atField m p .key_tr) (List.ofFn s.tr)
  rw [List.length_ofFn] at fr
  have digest : view (write key (atField m p .key_tr) (List.ofFn s.tr))
      (atField m p .key_tr) 64 = s.tr := by
    funext j
    unfold view line byte
    rw [writeAt _ _ _ j.val (by simp)]
    simp only [List.getElem_ofFn,Int.toNat_natCast]
    exact Fin.ext (Nat.mod_eq_of_lt (s.tr j).isLt)
  refine ⟨?_,?_,?_⟩
  · exact (fr.preserve apart).trans (by rw [← size]; exact readWrite ..)
  · exact (inserted p a.u64 (fun _ : Fin 1 => left) (parameters m).2.2.1).get 0
  · simp only [state,storeKey,mat,vec]
    rw [digest]

#print axioms builds
#print axioms wordReadback
#print axioms readback
end LatticePost.Reference.CSource.Typed
