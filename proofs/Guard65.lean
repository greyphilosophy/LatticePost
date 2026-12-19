import GuardInput
import WordJobs65

/-! The first-read bound includes every fixed challenge source, even
    when some of the sampled streams would be too short. -/
namespace LatticePost.Completion.Mode65
open PointMass Transform ClassicalGame Classical
open Wide (bundles)
open Stream (RandomMask maskWord)
noncomputable section
set_option exponentiation.threshold 90000
set_option maxHeartbeats 1200000

theorem noRepeat (src : Stream.Aux) (v : Seeds) :
    (((Stream.expansion src) v).val.map Prod.fst).Nodup := by
  rw [Stream.expansion,Stream.expandTape]
  split
  · dsimp only
    exact (Reference.Ball.challenge65 (Stream.ballTape src v) 248).1
  · split
    · rename_i h
      dsimp only
      exact (Reference.Ball.challenge65 (Stream.ballTape src v) (Classical.choose h)).1
    · decide +kernel

theorem discarded (a : Matrix) (sk : Secrets) (g : Stream.Aux)
    (m : Wide.Msg) (h : Oracle) (x : RandomMask) :
    Guard.paid (attempt a sk g m h x) ≤ Guard.paid (fromWords a sk (Stream.expansion g) m h x) := by
  unfold attempt fromWords
  cases Reference.Mode65.offsets m.idx x with
  | none => exact Nat.le_refl _
  | some z =>
    simp only [Option.bind_some,Option.map_some]
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _

variable (m : Job) (mu : Key → Digest) (k : Key) (src : Stream.Aux)

def bytes (h : Oracle) (b : Seeded.Bytes 5300) :=
  attempt k.2 (secret k.1) src (message m mu k) h (Reference.InputWords.read (n := 1325) b)

theorem tableMean :
    D m * total tables.xs (fun h => total (tuples 5300 256).xs
      (Guard.success (bytes m mu k src h))) ≤
      tables.xs.length*(tuples 5300 256).xs.length*G m := by
  have pos : 0 < seeds.xs.length := by rw [seeds.size]; exact Nat.pow_pos (by decide)
  refine Guard.under bundles.xs seeds tables (rule (Stream.expansion src) k)
    (message m mu k) _ _ (Nat.mul_pos Wide.nonempty pos)
    ((eventRate m mu _ (noRepeat src)).bound k) ?_
  intro h
  let req := message m mu k
  exact Guard.boundInput (n := 1325) bundles.xs (fun x => Stream.enough (maskWord req.idx) 1280 x)
    (lookup k.2 (secret k.1) (Stream.expansion src) req h)
    (attempt k.2 (secret k.1) src req h) _
    (discarded k.2 (secret k.1) src req h)
    (finiteLaw k.2 (secret k.1) (Stream.expansion src) req h Guard.paid)

def byteCount (t : Nat) :=
  total tables.xs (fun h => Reference.Signer.score (tuples 5300 256).xs
    (fun _ => 0) Reference.Signer.released (bytes m mu k src h) t)

theorem upper (t : Nat) :
    D m ^ t * byteCount m mu k src t ≤
      tables.xs.length * (tuples 5300 256).xs.length^t * wins (D m) (G m) (D m-G m) t :=
  Guard.schedule _ _ _ _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _) (tableMean m mu k src) t

#print axioms noRepeat
#print axioms tableMean
#print axioms upper
end
end LatticePost.Completion.Mode65
