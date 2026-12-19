import ReadField

/-! Expand the 3/4/10/13-bit blocks from exact-length byte strings.
    Both inverse laws use the conditional byte loads in Bits.field. -/
namespace LatticePost.Reference.Key
open Stream (Byte)
open Seeded (Bytes)
open PointMass (Tuple)
open Wire (front octets octetList)
variable {n b w : Nat}

def fields (w n : Nat) (xs : Bytes b) : Tuple n (2^w) :=
  fun i => Fin.ofNat _ (Bits.field (Bits.read xs) (i.val*w) w)

theorem blockEq (ok : Bits.supported w) (size : n*w = 8*b) (xs : Bytes b) :
    fields w n xs = Wire.emit (2^w) (Nat.two_pow_pos _) n (Wire.value xs) := by
  funext i
  simp only [fields,Bits.readField ok (Nat.le_of_eq size) xs i]
  exact Fin.ext (Nat.mod_eq_of_lt (Wire.emit (2^w) (Nat.two_pow_pos _) n (Wire.value xs) i).isLt)

theorem power (size : n*w = 8*b) : (2^w)^n = 256^b := by
  rw [← Nat.pow_mul,Nat.mul_comm w n,size,Nat.pow_mul]

theorem unpack (ok : Bits.supported w) (size : n*w = 8*b) (x : Tuple n (2^w)) :
    fields w n (octets b x) = x := by
  rw [blockEq ok size,Wire.packRound _ _ (Nat.le_of_eq (power size))]

theorem repack (ok : Bits.supported w) (size : n*w = 8*b) (xs : Bytes b) :
    octets b (fields w n xs) = xs := by
  rw [blockEq ok size,Wire.octets,Wire.readEmit,Wire.emitRead]
  rw [power size]
  exact Wire.valueBound xs

theorem split (xs : List Byte) (enough : n ≤ xs.length) :
    List.ofFn (front n xs) ++ xs.drop n = xs := by
  have e : List.ofFn (front n xs) = xs.take n := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left enough]
    intro j h _
    have hj : j < xs.length := by simp only [List.length_ofFn] at h; omega
    simp only [List.getElem_ofFn,front,List.getElem?_toArray,List.getElem?_eq_getElem hj,
      Option.getD_some,List.getElem_take]
  rw [e,List.take_append_drop]

theorem last (xs : List Byte) (size : xs.length = n) : List.ofFn (front n xs) = xs := by
  simpa only [List.drop_eq_nil_of_le (Nat.le_of_eq size),List.append_nil] using split xs (Nat.le_of_eq size.symm)

structure Layout where
  eta : Nat
  w : Nat
  n : Nat
  m : Nat
  shorts : Nat
  lows : Nat
  tops : Nat
  width : Bits.supported w
  range : 2*eta < 2^w
  shortSize : n*w = 8*shorts
  lowSize : m*13 = 8*lows
  topSize : m*10 = 8*tops

def mode44 : Layout :=
  ⟨2,3,2048,1024,768,1664,1280,by unfold Bits.supported; decide,by decide,rfl,rfl,rfl⟩
def mode65 : Layout :=
  ⟨4,4,2816,1536,1408,2496,1920,by unfold Bits.supported; decide,by decide,rfl,rfl,rfl⟩

#print axioms unpack
#print axioms repack
#print axioms split
end LatticePost.Reference.Key
