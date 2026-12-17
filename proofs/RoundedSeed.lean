import RoundedGap

/-! Generate the public key from the ideal key seed. The standard reader
    sees only its encoded key and public matrix expansion. All private
    reference data and lift coins are independent of key generation. -/
namespace LatticePost.RoundedBridge
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded Resources
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}
open FullColumn

variable (coins : Space X m) (aux : X → Aux) (p : Reader b R X)

def privateTables := product matrices worlds
theorem privatePos : 0 < privateTables.xs.length :=
  prodPos _ _ (tabPos _ _) posWorld

def fromKey (rho : Seed) (a : Matrix) (pub : Ordinary.Public) :=
  avg coins.xs fun x => avg pads.xs fun pad => avg privateTables.xs fun refs =>
    atPublic aux p (x,pad,rho,refs) a pub

def withBytes (mat : PublicTable) (pk : List Byte) : R :=
  match Wire.parseRole (false,pk) with
  | some (.keyHash rho pub) => fromKey coins aux p rho (mat rho) pub
  | _ => 0

theorem decoded (mat : PublicTable) (rho : Seed) (pub : Ordinary.Public) :
    withBytes coins aux p mat (Wire.publicBytes rho pub) =
      fromKey coins aux p rho (mat rho) pub := by
  have h := Wire.parseRender (.keyHash rho pub)
  rw [withBytes,show Wire.parseRole (false,Wire.publicBytes rho pub) = _ from h]

def seededScore := generated fun _ rho mat sk =>
  withBytes coins aux p mat (Wire.publicBytes rho (publicKey sk (mat rho)))

theorem seededMean :
    seededScore coins aux p = avg seeds32.xs fun rho =>
      structured fun a col => fromKey coins aux p rho a (Ordinary.compress col) := by
  rw [seededScore,setupLaw]
  have lookup (mat : PublicTable) (a : Matrix) (rho : Seed) :
      ClassicalStep.put mat rho a rho = a := by simp [ClassicalStep.put]
  have hide (rho : Seed) (refs : PublicTable × World) (sk : Witness) :
      planted (fun _ s mat v =>
        withBytes coins aux p mat (Wire.publicBytes s (publicKey v (mat s))))
        (rho,refs) sk = (fun a => fromKey coins aux p rho a (publicKey sk a)) := by
    funext a
    simp only [planted,decoded,lookup,avgConst _ pos32,avgConst _ pos64]
  have ctx : contexts = product seeds32 privateTables := rfl
  rw [ctx,productMean]
  simp only [hide,avgConst _ privatePos]
  simp only [publicKey,structured,witnesses]

theorem same : seededScore coins aux p = publicScore coins aux p := by
  rw [seededMean]
  have ctx : contexts = product seeds32 privateTables := rfl
  simp only [publicScore,backgrounds,ctx,productMean,structured,fromKey]
  simp only [avgSwap seeds32.xs coins.xs,avgSwap seeds32.xs pads.xs,
    avgSwap (tuples 2816 9).xs coins.xs,avgSwap (tuples 2816 9).xs pads.xs,
    avgSwap setups.xs coins.xs,avgSwap setups.xs pads.xs,
    avgSwap setups.xs privateTables.xs,avgSwap (tuples 2816 9).xs privateTables.xs]

theorem standardBound (q : Player b R X) (pos : 0 < coins.xs.length) :
    score coins aux q ≤ seededScore coins aux (lift q) + 2 * gap coins aux q := by
  rw [same]
  exact RoundedBridge.transfer coins aux q pos

#print axioms decoded
#print axioms seededMean
#print axioms same
#print axioms standardBound
end
end LatticePost.RoundedBridge
