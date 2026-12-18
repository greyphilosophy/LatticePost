import WirePacket

/-! A symbolic control case in the actual finite game. All profiles, payloads,
    local states and measurement trees are allowed. No reads or signing requests.
    This theorem does not use the abstract lower-bound model. -/
namespace LatticePost.NoCalls
open Stream Wire Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 42000
set_option maxHeartbeats 2000000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

theorem single (x : Input) (v : Seeds) (mass : R) :
    avg tables.xs (fun h => if v = h x then mass else 0) =
      (Nat.cast seeds.xs.length : R)⁻¹ * mass := by
  have h := expose tables seeds seedCount x
    (fun _ y => if v = y then mass else 0)
  simp only [avgConst _ oracleCount] at h
  rw [h,avg,oneAddress]; rfl

theorem terminal (a : Matrix) (rho : Seed) (pub : Ordinary.Public)
    (e : Aux) (r : Roots) (z : Pads) (past : Issued Payload) (p : Payload)
    (s : Signature) {mass : R} (pos : 0 ≤ mass) :
    avg tables.xs (fun h => killed (wins a rho pub (external e r z h) past p s) mass)
      ≤ (Nat.cast seeds.xs.length : R)⁻¹ * mass := by
  let x := Ordinary.checkPoint a pub (expansion e) (digest e rho pub (asFrame p)) s
  rw [← single x s.1]
  apply avgLe
  intro h
  unfold killed
  split
  · rename_i win
    simp only [Wire.wins,digestAgrees,expansionAgrees,hashAgrees] at win
    rw [if_pos (show s.1 = h x from win.2.2.2.2)]
    exact Preorder.le_refl _
  · split
    · exact pos
    · exact Preorder.le_refl _

theorem treeBound (a : Matrix) (rho : Seed) (pub : Ordinary.Public) (x : Witness)
    (e : Aux) (r : Roots) (z : Pads) (p : Wire.Program b R)
    (fit : WithinWire 0 0 p) (u : I → R) :
    avg tables.xs (fun h => playBytes a rho pub x (external e r z h) p [] u)
      ≤ (Nat.cast seeds.xs.length : R)⁻¹ * energy (coords b) u := by
  induction p generalizing u with
  | stop =>
    simp only [playBytes,avgZero]
    exact OrderedRing.mul_nonneg (@Fractions.pos R _ _ (by infer_instance) fieldFractions seeds.xs.length) (positiveEnergy _ _)
  | submit m s =>
    simp only [playBytes]
    exact terminal _ _ _ _ _ _ _ _ _ (positiveEnergy _ _)
  | read op k _ => exact False.elim ((Nat.lt_irrefl 0) fit.1)
  | attempt m k _ => exact False.elim ((Nat.lt_irrefl 0) fit.1)
  | see bs lab k ih =>
    simp only [playBytes]
    rw [avgSum]
    have h := sumLe bs.xs (fun j => ih j (fit j) (part lab j u))
    simp only [scalar,part,Hidden.partition] at h
    exact h

theorem boundMean (xs : List X) (pos : 0 < xs.length) {f : X → R} {v : R}
    (h : ∀ x, f x ≤ v) : avg xs f ≤ v := by
  have a := avgLe xs h
  rw [avgConst _ pos] at a
  exact a

theorem noCalls (e : Aux) (g : Wire.Strategy b R 0 0) :
    Wire.success e g ≤ (Nat.cast (2^384 : Nat) : R)⁻¹ := by
  have eq : seeds.xs.length = 2^384 := by rw [seeds.size]
  have h : (Nat.cast (2^384 : Nat) : R)⁻¹ = (Nat.cast seeds.xs.length : R)⁻¹ := by
    rw [eq]
  rw [h]
  unfold Wire.success sampleRaw
  apply boundMean _ posPads
  intro z
  apply boundMean _ (tabPos _ _)
  intro a
  apply boundMean _ (tabPos _ _)
  intro s
  apply boundMean _ pos32
  intro xi
  apply boundMean _ (tabPos _ _)
  intro r
  dsimp only
  apply killLe _ (@Fractions.pos R _ _ (by infer_instance) fieldFractions seeds.xs.length)
  refine Preorder.le_trans (treeBound _ _ _ _ _ _ _ _ (g.cap _) _) ?_
  rw [g.norm,Semiring.mul_one]
  exact Preorder.le_refl _

#print axioms single
#print axioms terminal
#print axioms treeBound
#print axioms noCalls
end
end LatticePost.NoCalls
