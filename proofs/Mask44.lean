import Fixed44
import StreamBuffers

/-! Finite mask sampler. A draw contains 1,069 independent uniform 32-bit
words. An undersized draw is a fatal error, distinct from a generic retry. -/

namespace LatticePost.Sign44
open PointMass
open Lean.Grind Classical
open ClassicalGame (replaceAt reindex prodSum)
open Adaptive (avg)
open Stream (asList swapDigits listTuple twiceDigits residueCodec cutoff enough collected
  fails miss bufferBound base baseCap)
open Seeded (Codec)
noncomputable section

set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LinearOrder R] [OrderedRing R]

def maskWord (i : Profile) := residueCodec (2^32) (source i) (positive i)
abbrev RandomMask := Tuple 1069 (2^32)
def maskTapes := tuples 1069 (2^32)
theorem maskPos : 0 < maskTapes.xs.length := by
  rw [maskTapes,Space.size]; exact Nat.pow_pos (by decide)

def trade (i : Profile) (p : RandomMask × Bundle) : RandomMask × Bundle :=
  let z := swapDigits (maskWord i) p.1 (p.2 i)
  (z.1,replaceAt (B := fun j => Mask (source j)) p.2 i z.2)

theorem used (i : Profile) (x : RandomMask) (d : Bundle)
    (ok : enough (maskWord i) 1024 x) :
    List.ofFn ((trade i (x,d)).2 i) =
      ((asList x).val.filterMap (maskWord i).read).take 1024 := by
  simpa only [trade,replaceAt,↓reduceDIte] using collected (maskWord i) x (d i) ok

theorem undoTrade (i : Profile) (p : RandomMask × Bundle) :
    trade i (trade i p) = p := by
  apply Prod.ext
  · simp [trade,replaceAt,twiceDigits]
  · funext j
    by_cases e : i = j
    · subst j; simp [trade,replaceAt,twiceDigits]
    · simp [trade,replaceAt,e]

theorem maskCap (i : Profile) :
    base (miss (maskWord i)) 1473 ≤ 2^32 + 131149*1472 := by
  let cut := 2^32 / source i * source i
  have bound : 2^32 < cut + 131149 := by
    have a := Nat.div_add_mod (2^32) (source i)
    rw [Nat.mul_comm] at a
    have := Nat.mod_lt (2^32) (positive i)
    have := (sizes i).2.2.2
    unfold cut
    omega
  refine baseCap _ _ (by decide) (fun x => (⟨x.val-cut,by omega⟩ : Fin 131149)) ?_
  intro x y hx hy eq
  have ge (v : Fin (2^32)) (h : miss (maskWord i) v) : cut ≤ v.val := by
    apply Nat.le_of_not_lt
    intro lt
    have a := (cutoff _ _ (positive i) v).mpr lt
    unfold miss maskWord at h
    cases e : (residueCodec (2^32) (source i) (positive i)).read v <;> simp [e] at h a
  have same := congrArg Fin.val eq
  simp only at same
  have := ge x hx
  have := ge y hy
  exact Fin.ext (by omega)

theorem maskTail (i : Profile) :
    avg maskTapes.xs (fun x => (Nat.cast (fails (maskWord i) 1024 x) : R)) ≤
      (Nat.cast (2^416 : Nat) : R)⁻¹ :=
  bufferBound (maskWord i) 1069 1024 1473 _ 416 (by decide) (by decide)
    (maskCap i) (by decide +kernel)

private theorem lengthRead {w d : Nat} (c : Codec w d) (xs : List (Fin w)) :
    (xs.filterMap c.read).length =
      (xs.map (fun x => (c.read x).isSome)).count true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons,List.map_cons,List.count_cons]
    cases e : c.read x <;> simp [ih]

/-- Swapping the first accepted residues preserves the entire cutoff
    pattern, including the event that fewer than 1,024 words survived. -/
theorem enoughTrade (i : Profile) (x : RandomMask) (d : Bundle) :
    enough (maskWord i) 1024 (trade i (x,d)).1 ↔ enough (maskWord i) 1024 x := by
  unfold enough
  simp only [trade,swapDigits,listTuple,lengthRead,Seeded.Codec.perm,Seeded.Codec.pattern]

def zerosBundle : Bundle := fun i _ => ⟨0,positive i⟩

/-- Decode the first 1,024 acceptable residues. The padding never enters a
    successful result, as shown by used. -/
def sampleWords (i : Profile) (x : RandomMask) : Option (Mask (source i)) :=
  if enough (maskWord i) 1024 x then some ((trade i (x,zerosBundle)).2 i)
  else none

private theorem sameTuple {n b : Nat} {x y : Tuple n b}
    (eq : List.ofFn x = List.ofFn y) : x = y := by
  have same : asList x = asList y := Subtype.ext eq
  simpa only [Stream.tupleList] using congrArg Stream.asTuple same

theorem enoughSwap {n w k d : Nat} (c : Codec w d) (x : Tuple n w) (z : Tuple k d) :
    enough c k (swapDigits c x z).1 ↔ enough c k x := by
  unfold enough
  simp only [swapDigits,listTuple,lengthRead,Seeded.Codec.perm,Seeded.Codec.pattern]

theorem acceptedSwap {n w k d : Nat} (c : Codec w d) (x : Tuple n w) (z z' : Tuple k d)
    (ok : enough c k x) : (swapDigits c x z).2 = (swapDigits c x z').2 :=
  sameTuple ((collected c x z ok).trans (collected c x z' ok).symm)

theorem sampleWordsEq (i : Profile) (x : RandomMask) (d : Bundle) :
    sampleWords i x =
      if enough (maskWord i) 1024 x then some ((trade i (x,d)).2 i) else none := by
  unfold sampleWords
  split
  · rename_i ok
    apply congrArg some
    exact sameTuple ((used i x zerosBundle ok).trans (used i x d ok).symm)
  · rfl

/-- Exact law with fatal exhaustion. On the right the buffer only decides
    whether enough words survived. Independent uniform offsets supply the
    actual mask. The left receives no independent offsets. -/
theorem wordLaw (i : Profile) (test : Option (Mask (source i)) → Nat) :
    total maskTapes.xs (fun x => test (sampleWords i x)) * bundles.xs.length =
    total maskTapes.xs (fun x => total bundles.xs (fun d =>
      test (if enough (maskWord i) 1024 x then some (d i) else none))) := by
  let wt := fun p : RandomMask × Bundle =>
    test (if enough (maskWord i) 1024 p.1 then some (p.2 i) else none)
  have perm := reindex (product maskTapes bundles) (trade i) (trade i)
    (undoTrade i) (undoTrade i) wt
  rw [prodSum,prodSum] at perm
  refine Eq.trans ?_ perm
  rw [scale]
  apply congrArg (total maskTapes.xs)
  funext x
  rw [Nat.mul_comm, ← constant]
  apply congrArg (total bundles.xs)
  funext d
  simp only [wt, enoughTrade, sampleWordsEq i x d]

/-- Outer none denotes buffer failure, inner none a normal rejection.
    A successful decode always uses the actual commitment hash. -/
def fromWords (a : Matrix) (sk : Secrets) (f : Expand) (m : Msg) (h : Oracle)
    (x : RandomMask) : Option (Option Signature) :=
  (sampleWords m.idx x).map fun z =>
    check (w := width m.idx) a sk f m.lo z (h (m.mu,encode (image a (draw m.lo z))))

theorem finiteLaw (a : Matrix) (sk : Secrets) (f : Expand) (m : Msg)
    (h : Oracle) (test : Option (Option Signature) → Nat) :
    total maskTapes.xs (fun x => test (fromWords a sk f m h x)) * bundles.xs.length =
    total maskTapes.xs (fun x => total bundles.xs (fun d =>
      test (if enough (maskWord m.idx) 1024 x then some (lookup a sk f m h d) else none))) := by
  refine Eq.trans (wordLaw m.idx (fun o => test (o.map fun z =>
    check (w := width m.idx) a sk f m.lo z (h (m.mu,encode (image a (draw m.lo z))))))) ?_
  apply congrArg (total maskTapes.xs)
  funext x
  apply congrArg (total bundles.xs)
  funext d
  split <;> rfl

#print axioms enoughTrade
#print axioms wordLaw
#print axioms finiteLaw
#print axioms maskTail
#print axioms used
#print axioms undoTrade

end
end LatticePost.Sign44
