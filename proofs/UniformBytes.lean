import InputWords
import SetupLaw

/-! Exact counts after replacing word draws by uniformly enumerated
    byte strings. The 1,024th matrix byte is kept as a separate factor. -/
namespace LatticePost.Reference.Setup
open PointMass ClassicalGame Seeded Stream
variable {X Y Z : Type} {a b c p n : Nat}

theorem relabelCount (xs : Space X a) (ys : Space Y b) (read : X → Y) (write : Y → X)
    (back : ∀ x, write (read x) = x) (forth : ∀ y, read (write y) = y) (f : Y → Nat) :
    total xs.xs (fun x => f (read x)) = total ys.xs f := by
  rw [← sameSpace (relabel xs read write back forth) ys f]
  exact (sumMap _ _ _).symm

theorem wordBytes (f : Tuple n (2^32) → Nat) :
    total (tuples (4*n) 256).xs (fun x => f (InputWords.read x)) =
    total (tuples n (2^32)).xs f :=
  relabelCount _ _ InputWords.read InputWords.write InputWords.writeRead InputWords.readWrite f

theorem shortBytes (xs : Space (Fin p → Bytes 500) a) (ys : Space (Batch p 1000 16) b)
    (f : Batch p 1000 16 → Nat) :
    total xs.xs (fun x => f (fun i => digitsAt (x i))) = total ys.xs f :=
  relabelCount xs ys (fun x i => digitsAt (x i)) (fun y i => Stream.shortPrefix (y i))
    (fun _ => funext fun _ => bytesRound _) (fun _ => funext fun _ => digitsRound _) f

def unpair (v : Fin p → Bytes 1024) : Batch p 341 16777216 × Bytes p :=
  (fun i => triples (v i),fun i => v i 1023)

def pair (v : Batch p 341 16777216 × Bytes p) : Fin p → Bytes 1024 :=
  fun i => withTail (v.1 i) (v.2 i)

theorem matrixBytes (xs : Space (Fin p → Bytes 1024) a)
    (ys : Space (Batch p 341 16777216) b) (f : Batch p 341 16777216 → Nat) :
    total xs.xs (fun x => f (fun i => triples (x i))) =
      256^p * total ys.xs f := by
  have h := relabelCount xs (product ys (tuples p 256)) unpair pair
    (fun _ => funext fun _ => allBytes _) (fun _ => Prod.ext
      (funext fun _ => tripleBytes _ _) (funext fun _ => rfl)) (fun v => f v.1)
  rw [prodSum] at h
  simp only [constant,Space.size,← scaleL] at h
  exact h

#print axioms wordBytes
#print axioms shortBytes
#print axioms matrixBytes
end LatticePost.Reference.Setup
