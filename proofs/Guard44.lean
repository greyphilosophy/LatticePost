import GuardInput
import ExpansionTables

/-! For a fixed expanded key and a fixed challenge expansion, average
    only over the commitment oracle and the private input bytes.
    Incomplete entries in the expansion table are allowed. -/
namespace LatticePost.Completion.Mode44
open PointMass (total tuples)
open Sign44 Classical
noncomputable section
set_option exponentiation.threshold 90000
set_option maxHeartbeats 1200000

theorem noRepeat (src : Wire.Source) (v : Sign44.Seeds) :
    (((extend (ball src)) v).val.map Prod.fst).Nodup := by
  rw [extend]
  cases h : ball src v with
  | none => decide +kernel
  | some c =>
    simp only [Option.getD_some]
    dsimp only [ball] at h
    exact (Reference.Ball.challenge44 (Stream.first 8 (src (false,List.ofFn v)))
      (fun i => src (false,List.ofFn v) (8+i.val)) c h).1

theorem discarded (a : Sign44.Matrix) (sk : Secrets) (g : Expansion)
    (m : Msg) (h : Oracle) (x : RandomMask) :
    Guard.paid (run a sk g m h x) ≤ Guard.paid (fromWords a sk (extend g) m h x) := by
  unfold run fromWords
  cases sampleWords m.idx x with
  | none => exact Nat.le_refl _
  | some z =>
    simp only [Option.bind_some,Option.map_some,report]
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

variable (m : Job) (mu : Key → Digest) (k : Key) (src : Wire.Source)

def bytes (h : Oracle) (b : Seeded.Bytes 4276) :=
  run k.2 (secret k.1) (ball src) (message m mu k) h (Reference.InputWords.read (n := 1069) b)

theorem tableMean :
    D m * total tables.xs (fun h => total (tuples 4276 256).xs
      (Guard.success (bytes m mu k src h))) ≤
      tables.xs.length*(tuples 4276 256).xs.length*G m := by
  have pos : 0 < seeds.xs.length := by rw [seeds.size]; exact Nat.pow_pos (by decide)
  refine Guard.under bundles.xs seeds tables (rule (extend (ball src)) k)
    (message m mu k) _ _ (Nat.mul_pos nonempty pos)
    ((eventRate m mu _ (noRepeat src)).bound k) ?_
  intro h
  let req := message m mu k
  exact Guard.boundInput (n := 1069) bundles.xs (fun x => Stream.enough (maskWord req.idx) 1024 x)
    (lookup k.2 (secret k.1) (extend (ball src)) req h)
    (run k.2 (secret k.1) (ball src) req h) _
    (discarded k.2 (secret k.1) (ball src) req h)
    (finiteLaw k.2 (secret k.1) (extend (ball src)) req h Guard.paid)

def byteCount (t : Nat) :=
  total tables.xs (fun h => Reference.Signer.score (tuples 4276 256).xs
    (fun _ => 0) Reference.Signer.released (bytes m mu k src h) t)

theorem upper (t : Nat) :
    D m ^ t * byteCount m mu k src t ≤
      tables.xs.length * (tuples 4276 256).xs.length^t * wins (D m) (G m) (D m-G m) t :=
  Guard.schedule _ _ _ _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _) (tableMean m mu k src) t

#print axioms noRepeat
#print axioms tableMean
#print axioms upper
end
end LatticePost.Completion.Mode44
