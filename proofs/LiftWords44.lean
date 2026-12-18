import Draw44

/-! A finite fair-word sampler for the public column lift. The 1,280
    words are independent 32-bit draws. Keep the first 1,024 below
    the cutoff and return no result if there are too few. -/
namespace LatticePost.Sign44.Security
open Lean.Grind PointMass Classical Hidden Coherent
open Adaptive (avg avgAdd avgSub avgConst avgLe avgSwap avgMul)
noncomputable section
set_option exponentiation.threshold 48000
attribute [local instance] Semiring.natCast
variable {R I : Type} {n : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

open Stream (asList swapDigits twiceDigits residueCodec cutoff enough collected
  fails miss bufferBound baseCap)

def liftCodec := residueCodec (2^32) 33562624 (by decide)
abbrev LiftTape := Tuple 1280 (2^32)
def tapes := tuples 1280 (2^32)
theorem tapeCount : 0 < tapes.xs.length := by
  rw [tapes.size]; exact Nat.pow_pos (by decide)

theorem liftCap : Stream.base (miss liftCodec) 32 ≤ 2^32 + 33562624 * 31 := by
  let cut := 2^32 / 33562624 * 33562624
  have bound : 2^32 < cut + 33562624 := by decide
  refine baseCap _ _ (by decide) (fun x => (⟨x.val-cut,by omega⟩ : Fin 33562624)) ?_
  intro x y hx hy eq
  have ge (v : Fin (2^32)) (h : miss liftCodec v) : cut ≤ v.val := by
    apply Nat.le_of_not_lt
    intro lt
    have ok := (cutoff _ 33562624 (by decide) v).mpr lt
    unfold miss liftCodec at h
    cases e : (residueCodec (2^32) 33562624 (by decide)).read v <;> simp [e] at h ok
  have e := congrArg Fin.val eq
  simp only at e
  have := ge x hx
  have := ge y hy
  exact Fin.ext (by omega)

theorem liftTail : (avg tapes.xs fun x => (Nat.cast (fails liftCodec 1024 x) : R)) ≤ eps 880 :=
  bufferBound liftCodec 1280 1024 32 _ 880 (by decide) (by decide) liftCap (by decide +kernel)

def liftDraw (x : LiftTape) : Option Coins :=
  if enough liftCodec 1024 x then some (swapDigits liftCodec x (fun _ => (0 : Ordinary.Coin))).2
  else none

theorem liftOutputs (x : LiftTape) (v : Coins) (ok : liftDraw x = some v) :
    List.ofFn v = ((List.ofFn x).filterMap liftCodec.read).take 1024 := by
  unfold liftDraw at ok
  split at ok
  · rename_i good
    rw [← Option.some.inj ok]
    have h := collected (m := 1024) liftCodec x (fun _ => (0 : Ordinary.Coin)) good
    simp only [Stream.asList] at h
    exact h
  · cases ok

theorem liftLaw (test : Coins → R) :
    (avg tapes.xs fun x => ((liftDraw x).map test).getD 0) =
    (avg tapes.xs fun x => if enough liftCodec 1024 x then avg coins.xs test else 0) := by
  let wt := fun p : LiftTape × Coins => if enough liftCodec 1024 p.1 then test p.2 else 0
  let flip := fun p : LiftTape × Coins => swapDigits liftCodec p.1 p.2
  have h := Adaptive.rearrange tapes coins wt flip flip
    (fun p => twiceDigits _ _ _) (fun p => twiceDigits _ _ _)
  refine Eq.trans ?_ (h.trans ?_)
  · apply congrArg (avg tapes.xs)
    funext x
    refine Eq.trans (avgConst _ coinCount _).symm ?_
    apply congrArg (avg coins.xs)
    funext v
    simp only [wt,flip,enoughSwap,liftDraw]
    split
    · rename_i good
      rw [Option.map_some,Option.getD_some,acceptedSwap _ _ _ v good]
    · rfl
  · apply congrArg (avg tapes.xs)
    funext x
    split <;> simp_all only [wt,↓reduceIte,Adaptive.avgZero]

def lifted (test : Trial R) (a : Matrix) (p : Public) :=
  avg tapes.xs fun x => ((liftDraw x).map (fun v => test a (unflatten (fill p v)))).getD 0

def reround (test : Trial R) : Trial R := fun a t => lifted test a (compress t)

theorem sampledLift (test : Trial R) (cap : ∀ a t, test a t ≤ 1) (a : Matrix) (p : Public) :
    resample test a p ≤ lifted test a p + eps 880 := by
  rw [lifted,liftLaw]
  have bound : resample test a p ≤ 1 := avgCap _ coinCount fun _ => cap a _
  have old : resample test a p ≤ resample test a p + 0 := by
    rw [Semiring.add_zero]; exact Preorder.le_refl _
  have h := discard tapes.xs tapeCount (enough liftCodec 1024) _
    (Stream.fails_iff _ _) OrderedRing.zero_le_one (Preorder.le_refl _) liftTail bound old
  rw [Semiring.mul_one,Semiring.add_comm (0:R),Semiring.add_zero] at h
  exact h

#print axioms liftOutputs
#print axioms liftTail
#print axioms liftLaw
#print axioms sampledLift
end
end LatticePost.Sign44.Security
