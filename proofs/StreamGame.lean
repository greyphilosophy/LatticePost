import StreamRoute

/-! Direct game with one coherent stream interface. Prove score and
    counter preservation under compilation into the seeded game. -/
namespace LatticePost.Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

inductive Script (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R] : Type 1
  | stop
  | submit (m : Frame) (s : Signature)
  | read (r : Access b R) (next : Script b R)
  | see {B : Type} {l : Nat} (bs : Space B l) (lab : I → B) (next : B → Script b R)
  | attempt (m : Frame) (next : Option Signature → Script b R)

def FitsX : Nat → Nat → Nat → Script b R → Prop
  | _, _, _, .stop => True
  | q, _, _, .submit _ _ => 0 < q
  | q, t, k, .read _ next => 3 ≤ q ∧ 2 ≤ k ∧ FitsX (q-3) t (k-2) next
  | q, t, k, .see _ _ next => ∀ j, FitsX q t k (next j)
  | q, t, k, .attempt _ next => 0 < t ∧ ∀ o, FitsX q (t-1) k (next o)

structure Plan (b : Space I n) (R : Type) [Field R] [LinearOrder R] [OrderedRing R]
    (q t k : Nat) where
  search : Seed → Ordinary.Public → Script b R
  initial : Seed → Ordinary.Public → I → R
  norm : ∀ rho p, energy (coords b) (initial rho p) = 1
  cap : ∀ rho p, FitsX q t k (search rho p)

variable (e : Aux) (pad : Pads) (a : PublicTable) {q t k : Nat}

def lowerX : Script b R → Tree b R
  | .stop => .stop
  | .submit m s => .submit m s
  | .read r next =>
    .setup (.root (stage1 e r)) <| .setup (.short (stage2 e pad r)) <|
      .read (stage3 e pad a r) (lowerX next)
  | .see bs lab next => .see bs lab fun i => lowerX (next i)
  | .attempt m next => .attempt m fun o => lowerX (next o)

theorem lowerFits (tree : Script b R) (fit : FitsX q t k tree) :
    Fits q t k (lowerX e pad a tree) := by
  induction tree generalizing q t k with
  | stop => trivial
  | submit _ _ => exact fit
  | read r next ih =>
    rw [FitsX] at fit
    simp only [lowerX,Seeded.Fits]
    exact ⟨by omega,by omega,by omega,by omega,by omega,ih fit.2.2⟩
  | see _ _ _ ih => exact fun i => ih i (fit i)
  | attempt _ _ ih => exact ⟨fit.1,fun o => ih o (fit.2 o)⟩

def build (g : Plan b R q t k) : Strategy b R q t k where
  expand := expansion e
  digest := digest e
  search rho mat p := lowerX e pad mat (g.search rho p)
  initial rho _ := g.initial rho
  norm _ _ _ := g.norm _ _
  bound _ _ _ := lowerFits _ _ _ _ (g.cap _ _)

def playX (r : Roots) (rho : Seed) (p : Ordinary.Public)
    (act : Wide.Action) : Script b R → Issued Frame → Oracle → (I → R) → R
  | .stop, _, _, _ => 0
  | .submit m s, past, h, u =>
      winValue (lpCheck (a rho) p (expansion e) (digest e rho p) past m s) h (energy (coords b) u)
  | .read op next, past, h, u => playX r rho p act next past h (direct op (view e r pad h) u)
  | .see bs lab next, past, h, u => sum bs.xs fun j =>
      playX r rho p act (next j) past h (part lab j u)
  | .attempt m next, past, h, u => avg Wide.bundles.xs fun z => avg seeds.xs fun v =>
      let out := act (request (digest e rho p) m) z v h
      playX r rho p act (next out.1) (record (a rho) p (expansion e) past m out.1) out.2 u

theorem scoreEq (w : World) (rho : Seed) (p : Ordinary.Public) (act : Wide.Action)
    (tree : Script b R) (past : Issued Frame) (h : Oracle) (u : I → R) :
    runQ (a rho) p (expansion e) (digest e rho p) act
      (freeze w (lowerX e pad a tree)) past h u =
    playX e (routed pad a w.2) a w.1 rho p act tree past h u := by
  induction tree generalizing past h u with
  | stop => rfl
  | submit _ _ => rfl
  | read op next ih => simp only [lowerX,freeze,runQ,playX,routeState,ih]
  | see bs lab next ih => simp only [lowerX,freeze,runQ,playX,ih]
  | attempt m next ih => simp only [lowerX,freeze,runQ,playX,ih]

variable (g : Plan b R q t k)

def judgeX (r : Roots) (rho : Seed) (sk : Witness) :=
  let p := publicKey sk (a rho)
  let act := real (Wide.honest (a rho) (Recovery.secrets sk) (expansion e))
  avg tables.xs fun h => playX e pad a r rho p act (g.search rho p) [] h (g.initial rho p)

theorem judgeEq (w : World) (rho : Seed) (sk : Witness) :
    Seeded.honest (build e pad g) w rho a sk = judgeX e (routed pad a w.2) a g w.1 rho sk := by
  have same : put a rho (a rho) = a := by
    funext j; by_cases eq : j = rho <;> simp [put,eq]
  simp only [Seeded.honest,lpAt,game,wrap,build,same,scoreEq,judgeX]

/-- Draw the raw stream tables first. Auxiliary independent digits only
    complete exhausted prefixes. The finite game can report these separately. -/
def sampleRaw (test : Pads → PublicTable → Shorts → Roots → RootValue → R) :=
  avg pads.xs fun z => avg matrices.xs fun mat => avg shorts.xs fun s =>
    avg seeds32.xs fun xi => avg rawRoots.xs fun r =>
      test z (fun i => complete matrixWord (z.1 i) (mat i))
        (fun i => complete shortWord (z.2 i) (s i))
        (fun i => parse (r i)) (parse (r xi))

def success := sampleRaw (fun z mat s r key =>
  judgeX e z mat g r key.1 (s key.2.1))

theorem rawEq : success e g = avg pads.xs fun z => seeded (build e z g) := by
  let test := fun (z : Pads) (mat : PublicTable) (s : Shorts) =>
    avg seeds32.xs fun xi => avg rawRoots.xs fun r =>
      judgeX e z mat g (fun i => parse (r i)) (parse (r xi)).1 (s (parse (r xi)).2.1)
  refine Eq.trans (jointLaw test) ?_
  apply congrArg (avg pads.xs)
  funext z
  rw [seeded,← byteSetup]
  simp only [test,fromBytes,judgeEq,avgSwap seeds32.xs shorts.xs,
    avgSwap rawRoots.xs shorts.xs,avgSwap seeds32.xs matrices.xs,
    avgSwap rawRoots.xs matrices.xs,avgSwap shorts.xs matrices.xs]

theorem rawBound (hq : q ≤ 2^125) (ht : t ≤ 2^104) (hk : k ≤ 2^60) :
    success e g ≤ (avg pads.xs fun z =>
      ordinarySuccess (build e z g) + 2 * decision (build e z g) + pairSuccess (build e z g)) +
      (Nat.cast (2^133 : Nat) : R)⁻¹ := by
  rw [rawEq]
  have h := avgLe pads.xs fun z => capped (build e z g) hq ht hk
  rw [avgAdd,avgConst _ posPads] at h
  exact h

#print axioms rawEq
#print axioms rawBound
#print axioms lowerFits
#print axioms scoreEq
#print axioms judgeEq
end
end LatticePost.Stream
