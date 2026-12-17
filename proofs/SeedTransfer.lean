import SeedSetup

/-! Remove the root first and the short-vector table entry second.
    Only the external probes may depend on either private table. -/
namespace LatticePost.Seeded
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

structure Strategy (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R]
    (q t k : Nat) where
  expand : Expand
  digest : Seed → Ordinary.Public → DigestFn
  search : Seed → PublicTable → Ordinary.Public → Tree b R
  initial : Seed → PublicTable → Ordinary.Public → I → R
  norm : ∀ rho mat p, energy (coords b) (initial rho mat p) = 1
  bound : ∀ rho mat p, Fits q t k (search rho mat p)

variable {q t k : Nat} (g : Strategy b R q t k)

/-- The expanded game supplies A. Every public matrix lookup at rho
    uses that same A. The other cells and private tables are independent. -/
def wrap (c : Context) : Case b R q t where
  expand := g.expand
  digest _ := g.digest c.1
  strategy a p := freeze c.2.2 (g.search c.1 (put c.2.1 c.1 a) p)
  start a := g.initial c.1 (put c.2.1 c.1 a)
  norm _ _ := g.norm _ _ _
  budget _ _ := counts _ _ (g.bound _ _ _)

def honest : Judge R := fun w rho mat sk =>
  lpAt (wrap g (rho,mat,w)) sk (mat rho)

def seeded := generated (honest g)
def reference := avg contexts.xs fun c => lp (wrap g c)

theorem keyShift (xs : Space X m) (w : World) (z : X → World)
    (near : ∀ (r : Probe b R) h, Local w z r h) (pos : 0 < m)
    (rho : Seed) (mat : PublicTable) (sk : Witness) :
    (avg xs.xs fun x => honest g (z x) rho mat sk) ≤
      honest g w rho mat sk + loss R k m := by
  let a := mat rho
  let p := publicKey sk a
  let tree := g.search rho (put mat rho a) p
  let u := g.initial rho (put mat rho a) p
  let act := real (Wide.honest a (Recovery.secrets sk) g.expand)
  have per (h : Oracle) := shiftMean a p g.expand (g.digest rho p) act xs w z near tree [] h u
    (g.bound _ _ _) (g.norm _ _ _) pos
  have mean := avgLe tables.xs per
  rw [avgSwap tables.xs xs.xs,avgAdd,avgConst _ oracleCount] at mean
  exact mean

theorem dropRoot (c : Context) (a : Matrix) (sk : Witness) (s : ShortSeed) (aux : Seed) :
    (avg seeds32.xs fun xi => honest g (put c.2.2.1 xi (c.1,s,aux),put c.2.2.2 s sk)
      c.1 (put c.2.1 c.1 a) sk) ≤
    honest g (c.2.2.1,put c.2.2.2 s sk) c.1 (put c.2.1 c.1 a) sk + loss R k (2^256) :=
  keyShift g seeds32 (c.2.2.1,put c.2.2.2 s sk) _ (rootLocal _ (c.1,s,aux))
    (Nat.pow_pos (by decide)) _ _ _

theorem dropShort (c : Context) (a : Matrix) (sk : Witness) :
    (avg seeds64.xs fun s => honest g (c.2.2.1,put c.2.2.2 s sk)
      c.1 (put c.2.1 c.1 a) sk) ≤
    honest g c.2.2 c.1 (put c.2.1 c.1 a) sk + loss R k (2^512) :=
  keyShift g seeds64 c.2.2 _ (shortLocal _ sk) (Nat.pow_pos (by decide)) _ _ _

def setupLoss (R : Type) [Field R] (k : Nat) :=
  loss R k (2^512) + loss R k (2^256)

theorem putTwice (mat : PublicTable) (rho : Seed) (a : Matrix) :
    put (put mat rho a) rho a = put mat rho a := by
  funext y
  by_cases h : y = rho <;> simp [put,h]

theorem wrapped (rho : Seed) (mat : PublicTable) (a : Matrix) (w : World) :
    (wrap g (rho,put mat rho a,w)).strategy a = (wrap g (rho,mat,w)).strategy a ∧
    (wrap g (rho,put mat rho a,w)).start a = (wrap g (rho,mat,w)).start a := by
  simp only [wrap,putTwice,and_self]

theorem sameKey (c : Context) (a : Matrix) (sk : Witness) :
    honest g c.2.2 c.1 (put c.2.1 c.1 a) sk = lpAt (wrap g c) sk a := by
  have eq : put c.2.1 c.1 a c.1 = a := by simp [put]
  unfold honest lpAt game
  rw [eq,(wrapped g c.1 c.2.1 a c.2.2).1,(wrapped g c.1 c.2.1 a c.2.2).2]
  rfl

theorem remove (c : Context) (sk : Witness) (a : Matrix) :
    planted (honest g) c sk a ≤ lpAt (wrap g c) sk a + setupLoss R k := by
  have h := avgLe seeds64.xs fun s => avgLe seeds32.xs (dropRoot g c a sk s)
  simp only [avgConst _ pos32,avgAdd,avgConst _ pos64] at h
  have last := dropShort g c a sk
  rw [sameKey] at last
  unfold planted setupLoss
  exact Preorder.le_trans h (by rw [← Semiring.add_assoc]
                                exact OrderedAdd.add_le_add last (Preorder.le_refl _))

theorem transfer : seeded g ≤ reference g + setupLoss R k := by
  rw [seeded,setupLaw]
  have h := avgLe contexts.xs fun c => avgLe witnesses.xs fun sk => avgLe setups.xs (remove g c sk)
  simp only [avgAdd,avgConst _ setupCount,avgConst _ (show 0 < witnesses.xs.length from secretCount),
    avgConst _ posContext] at h
  exact h

#print axioms dropRoot
#print axioms dropShort
#print axioms sameKey
#print axioms remove
#print axioms transfer
end
end LatticePost.Seeded
