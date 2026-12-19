import Initialized

/-! A verifier reading a longer prefix of the same stream gets the
    same signed positions. No completion convention is used at a
    successfully parsed seed. -/
namespace LatticePost.Sign44
open Stream (Byte Tape)
open Wire (Source)

def finishPrefix (ts : List ClassicalGame.Term) : Option Challenge :=
  if ok : ts.length = 39 then some ⟨ts,ok⟩ else none

/-- Ordinary expansion on n index bytes after the eight sign bytes. -/
def prefixBall (src : Source) (n : Nat) (v : Seeds) : Option Challenge :=
  let tape := src (false,List.ofFn v)
  let ts := (Stream.indices tape n).foldl (insertAt (Stream.first 8 tape)) []
  finishPrefix ts

theorem atLimit (src : Source) (v : Seeds) : prefixBall src 248 v = ball src v := rfl

theorem keepPrefix (src : Source) (v : Seeds) (c : Challenge) {k n : Nat}
    (le : k ≤ n) (filled : prefixBall src k v = some c) : prefixBall src n v = some c := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  dsimp only [prefixBall,Stream.indices] at filled ⊢
  simp only [List.ofFn_add,List.foldl_append,Fin.coe_castLE]
  have h := filled
  unfold finishPrefix at filled
  split at filled
  · rename_i len
    rw [stable _ _ len]
    exact h
  · contradiction

theorem continued (src : Source) (v : Seeds) (c : Challenge) {n : Nat}
    (le : 248 ≤ n) (ok : ball src v = some c) : prefixBall src n v = some c :=
  keepPrefix _ _ _ le ok

theorem agrees (src : Source) {n : Nat} (le : 248 ≤ n) :
    ∀ v c, ball src v = some c → extend (prefixBall src n) v = c := by
  intro v c ok
  rw [extend,continued src v c le ok,Option.getD_some]

#print axioms continued
#print axioms agrees
end LatticePost.Sign44

namespace LatticePost.Stream

theorem longer65 (s : Tape) {k n : Nat} (le : k ≤ n)
    (ok : (sample s k).length = 49) : sample s n = sample s k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold sample indices at *
  simp only [List.ofFn_add,List.foldl_append,Fin.coe_castLE]
  rw [stable _ _ ok]

#print axioms longer65
end LatticePost.Stream
