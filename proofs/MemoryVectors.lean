import MemoryObjects
import KeySetup

/-! Whole-field stores in the unsigned word chunk. Keep the matrix in
    row-major order. No narrowing is built into the store function. -/
namespace LatticePost.Reference.CSource.Typed
open Recovery (Mode)
open Transform (Index)
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def place {n : Nat} (a : Chunk) (p : Addr) (v : Fin n → Nat) : Chunk := fun q =>
  let delta := q.offset - p.offset
  if h : q.base = p.base ∧ 0 ≤ delta ∧ delta.toNat < n then
    v ⟨delta.toNat,h.2.2⟩
  else a q

theorem atPlace {n : Nat} (a : Chunk) (p : Addr) (v : Fin n → Nat) (i : Fin n) :
    place a p v (shift p i.val) = (v i : Int) := by
  simp [place,shift,show p.offset + (i.val : Int) - p.offset = i.val by omega]

theorem placeFrame {n : Nat} (a : Chunk) (p : Addr) (v : Fin n → Nat) :
    Frame a (place a p v) p n := by
  refine frameIff.mpr ?_
  intro q sep
  unfold separated at sep
  simp only [place]
  split
  · omega
  · rfl

theorem placeTyped {n : Nat} {a : Chunk} {v : Fin n → Nat} (p : Addr)
    (typed : ∀ q, is_uint32 (a q)) (fits : ∀ j, is_uint32 (v j)) :
    ∀ q, is_uint32 (place a p v q) := by
  intro q
  simp only [place]
  split
  · exact fits _
  · exact typed _

def fetch (m : Mode) (p : Addr) (a : Chunk) (f : Member) (i : Nat) :=
  (a (atIndex m p f i)).toNat

def Has {n : Nat} (m : Mode) (p : Addr) (a : Chunk) (f : Member) (v : Fin n → Nat) :=
  (member m f).count = n ∧ ∀ i : Fin n, a (atIndex m p f i.val) = (v i : Int)

theorem inserted {m : Mode} {f : Member} {n : Nat} (p : Addr) (a : Chunk)
    (v : Fin n → Nat) (size : (member m f).count = n) :
    Has m p (place a (atField m p f) v) f v :=
  ⟨size,atPlace a _ v⟩

theorem Has.keep {m : Mode} {p : Addr} {a : Chunk} {f g : Member} {n k : Nat}
    {u : Fin n → Nat} (h : Has m p a f u) (v : Fin k → Nat)
    (size : (member m g).count = k) (owner : isKey g = isKey f) (diff : g ≠ f) :
    Has m p (place a (atField m p g) v) f u := by
  have fr := placeFrame a (atField m p g) v
  subst k
  exact ⟨h.1,fun i => (siblings owner diff fr ⟨i.val,by rw [h.1]; exact i.isLt⟩).trans (h.2 i)⟩

theorem Has.get {m : Mode} {p : Addr} {a : Chunk} {f : Member} {n : Nat}
    {u : Fin n → Nat} (h : Has m p a f u) (i : Fin n) :
    fetch m p a f i.val = u i := by
  rw [fetch,h.2 i,Int.toNat_natCast]

def vectors (m : Mode) (p : Addr) (a : Chunk) (l k : Nat) : Expansion.Stored l k :=
  let row := fun (f : Member) (i : Nat) (j : Index) => fetch m p a f (256*i+j.val)
  ⟨fun i => row .key_s1 i.val,fun i => row .key_s2 i.val,fun i => row .key_t0 i.val⟩

theorem unflatten {m : Mode} {p : Addr} {a : Chunk} {f : Member} {n : Nat}
    {v : Fin n → Polynomial.Words} (h : Has m p a f (Polynomial.flat v)) :
    (fun (i : Fin n) (j : Index) => fetch m p a f (256*i.val+j.val)) = v := by
  funext i j
  have lt : 256*i.val+j.val < n*256 := by omega
  rw [h.get ⟨_,lt⟩]
  unfold Polynomial.flat
  dsimp only
  congr 1 <;> apply Fin.ext <;> dsimp only <;> omega

def loadMatrix (m : Mode) (p : Addr) (a : Chunk) (n : Nat) : PointMass.Tuple n 8380417 :=
  fun i => Fin.ofNat 8380417 (fetch m p a .key_a i.val)

theorem matrixEq {m : Mode} {p : Addr} {a : Chunk} {n : Nat} {v : PointMass.Tuple n 8380417}
    (h : Has m p a .key_a (fun i => (v i).val)) : loadMatrix m p a n = v := by
  funext i
  unfold loadMatrix
  rw [h.get i]
  exact Fin.ext (Nat.mod_eq_of_lt (v i).isLt)

#print axioms atPlace
#print axioms placeFrame
#print axioms placeTyped
#print axioms Has.keep
#print axioms unflatten
#print axioms matrixEq
end LatticePost.Reference.CSource.Typed
