import StreamMask

/-! A fatal setup or signing error ends the experiment without a win. -/
namespace LatticePost.Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

open Classical in
def killed (ok : Prop) (v : R) := if ok then v else 0

omit [OrderedRing R] in
theorem killLe (ok : Prop) {v w : R} (pos : 0 ≤ w) (h : v ≤ w) : killed ok v ≤ w := by
  unfold killed; split <;> assumption

theorem meanPos (xs : List X) {f : X → R} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg xs f := by
  have a := avgLe xs h
  rw [avgZero] at a
  exact a

variable (e : Aux) (pad : Pads) (a : PublicTable) (r : Roots) (rho : Seed)
variable (p : Ordinary.Public)

def trial (s : Scheme) (m : Wide.Msg) (h : Oracle) (z : Wide.Bundle) :=
  s.check m z (h (s.point m z))

theorem realStep (s : Scheme) (m : Frame) (next : Option Signature → Script b R)
    (past : Issued Frame) (h : Oracle) (u : I → R) :
    playX e pad a r rho p (real s) (.attempt m next) past h u =
      avg Wide.bundles.xs fun z =>
        playX e pad a r rho p (real s) (next (trial s (request (digest e rho p) m) h z))
          (record (a rho) p (expansion e) past m (trial s (request (digest e rho p) m) h z)) h u := by
  simp only [playX,real,trial,avgConst _ seedCount]

theorem positive (s : Scheme) (tree : Script b R) (past : Issued Frame) (h : Oracle) (u : I → R) :
    0 ≤ playX e pad a r rho p (real s) tree past h u := by
  induction tree generalizing past u with
  | stop => exact Preorder.le_refl _
  | submit m sig =>
    rw [playX,winValue]
    split
    · exact positiveEnergy _ _
    · exact Preorder.le_refl _
  | read op next ih => rw [playX]; exact ih _ _
  | see bs lab next ih => rw [playX]; exact sumPos _ _ fun j => ih j _ _
  | attempt m next ih => rw [realStep]; exact meanPos _ fun _ => ih _ _ _

/-- The verifier remains total. Only calls by the signer use a bounded ball tape. -/
def limited (s : Scheme) : Script b R → Issued Frame → Oracle → (I → R) → R
  | .stop, _, _, _ => 0
  | .submit m sig, past, h, u =>
      winValue (lpCheck (a rho) p (expansion e) (digest e rho p) past m sig) h (energy (coords b) u)
  | .read op next, past, h, u => limited s next past h (direct op (view e r pad h) u)
  | .see bs lab next, past, h, u => sum bs.xs fun j =>
      limited s (next j) past h (part lab j u)
  | .attempt m next, past, h, u => avg maskTapes.xs fun x => avg Wide.bundles.xs fun z =>
      let d := trade m.idx (x,z) |>.2
      let msg := request (digest e rho p) m
      killed (enough (maskWord m.idx) 1280 x ∧ bad e (h (s.point msg d)) = false)
        (limited s (next (trial s msg h d)) (record (a rho) p (expansion e) past m (trial s msg h d)) h u)

theorem limitedLe (s : Scheme) (tree : Script b R) (past : Issued Frame) (h : Oracle) (u : I → R) :
    limited e pad a r rho p s tree past h u ≤
      playX e pad a r rho p (real s) tree past h u := by
  induction tree generalizing past u with
  | stop => exact Preorder.le_refl _
  | submit _ _ => exact Preorder.le_refl _
  | read op next ih => rw [limited,playX]; exact ih _ _
  | see bs lab next ih => rw [limited,playX]; exact sumLe _ fun j => ih j _ _
  | attempt m next ih =>
    rw [limited,realStep,← maskLaw m.idx]
    exact avgLe _ fun x => avgLe _ fun z =>
      killLe _ (positive _ _ _ _ _ _ _ _ _ _ _) (ih _ _ _)

def ready (key : RootValue) :=
  (∀ i, enough matrixWord 256 (pad.1 key.1 i)) ∧
  (∀ i, enough shortWord 256 (pad.2 key.2.1 i))

variable {q t k : Nat} (g : Plan b R q t k)

def finiteSuccess := sampleRaw (fun z mat s root key =>
  let x := s key.2.1
  let pub := publicKey x (mat key.1)
  let rule := Wide.honest (mat key.1) (Recovery.secrets x) (expansion e)
  killed (ready z key) (avg tables.xs fun h =>
    limited e z mat root key.1 pub rule (g.search key.1 pub) [] h (g.initial key.1 pub)))

theorem finiteLe : finiteSuccess e g ≤ success e g := by
  unfold finiteSuccess success sampleRaw
  refine avgLe _ fun z => avgLe _ fun mat => avgLe _ fun ss =>
    avgLe _ fun xi => avgLe _ fun root => ?_
  unfold judgeX
  exact killLe _ (meanPos _ fun _ => positive _ _ _ _ _ _ _ _ _ _ _)
    (avgLe _ fun _ => limitedLe _ _ _ _ _ _ _ _ _ _ _)

theorem finiteBound (hq : q ≤ 2^125) (ht : t ≤ 2^104) (hk : k ≤ 2^60) :
    finiteSuccess e g ≤ (avg pads.xs fun z =>
      ordinarySuccess (build e z g) + 2 * decision (build e z g) + pairSuccess (build e z g)) +
      (Nat.cast (2^133 : Nat) : R)⁻¹ :=
  Preorder.le_trans (finiteLe e g) (rawBound e g hq ht hk)

#print axioms realStep
#print axioms positive
#print axioms limitedLe
#print axioms finiteLe
#print axioms finiteBound
end
end LatticePost.Stream
