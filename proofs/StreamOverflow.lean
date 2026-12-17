import StreamAlarm

/-! Apply the overflow estimate before any hidden setup entries are removed. -/
namespace LatticePost.Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

variable (e : Aux) (pad : Pads) (a : PublicTable) (r : Roots) (rho : Seed) (p : Ordinary.Public)
variable (s : Scheme)

def alarmX : Script b R → Oracle → (I → R) → R
  | .stop, _, _ => 0
  | .submit _ _, _, _ => 0
  | .read op next, h, u => alarmX next h (direct op (view e r pad h) u)
  | .see bs lab next, h, u => sum bs.xs fun j => alarmX (next j) h (part lab j u)
  | .attempt m next, h, u => avg Wide.bundles.xs fun z =>
      let msg := request (digest e rho p) m
      if bad e (h (s.point msg z)) then energy (coords b) u
      else alarmX (next (trial s msg h z)) h u

theorem alarmEq (w : World) (tree : Script b R) (h : Oracle) (u : I → R) :
    overflow e s (digest e rho p) (freeze w (lowerX e pad a tree)) h u =
    alarmX e (routed pad a w.2) w.1 rho p s tree h u := by
  induction tree generalizing u with
  | stop | submit _ _ => rfl
  | read op next ih => simp only [lowerX,freeze,overflow,alarmX,routeState,ih]
  | see bs lab next ih => simp only [lowerX,freeze,overflow,alarmX,ih]
  | attempt m next ih => simp only [lowerX,freeze,overflow,alarmX,ih]

variable {q t k : Nat} (g : Plan b R q t k)

def report : Judge R := fun w label mat sk =>
  let pub := publicKey sk (mat label)
  let rule := Wide.honest (mat label) (Recovery.secrets sk) (expansion e)
  avg tables.xs fun h => overflow e rule (digest e label pub)
    (freeze w (lowerX e pad mat (g.search label pub))) h (g.initial label pub)

def event (key : RootValue) (small : Shorts) :=
  let sk := small key.2.1
  let pub := publicKey sk (a key.1)
  let rule := Wide.honest (a key.1) (Recovery.secrets sk) (expansion e)
  avg tables.xs fun h => alarmX e pad r key.1 pub rule (g.search key.1 pub) h (g.initial key.1 pub)

def alarmScore := sampleRaw (fun z mat small root key => event e z mat root g key small)

theorem reportEq : alarmScore e g = avg pads.xs (fun z => generated (report e z g)) := by
  let test := fun (z : Pads) (mat : PublicTable) (small : Shorts) =>
    avg seeds32.xs fun xi => avg rawRoots.xs fun root =>
      event e z mat (fun i => parse (root i)) g (parse (root xi)) small
  refine Eq.trans (jointLaw test) ?_
  apply congrArg (avg pads.xs)
  funext z
  rw [← byteSetup]
  simp only [test,fromBytes,report,alarmEq,event,avgSwap seeds32.xs shorts.xs,
    avgSwap rawRoots.xs shorts.xs,avgSwap seeds32.xs matrices.xs,
    avgSwap rawRoots.xs matrices.xs,avgSwap shorts.xs matrices.xs]

theorem plantedAlarm (hq : q ≤ 2^125) (ht : t ≤ 2^104) (c : Context) (sk : Witness) :
    avg setups.xs (planted (report e pad g) c sk) ≤
    Nat.cast t * badMean e + (Nat.cast (2^918 : Nat) : R)⁻¹ := by
  unfold planted
  simp only [avgSwap setups.xs seeds64.xs,avgSwap setups.xs seeds32.xs]
  apply meanBound _ pos64
  intro small
  apply meanBound _ pos32
  intro aux
  apply meanBound _ pos32
  intro xi
  let w : World := (put c.2.2.1 xi (c.1,small,aux),put c.2.2.2 small sk)
  let mat := fun a => put c.2.1 c.1 a
  let pub := publicKey sk
  let rule := fun a => Wide.honest a (Recovery.secrets sk) (expansion e)
  let tree := fun a => freeze w (lowerX e pad (mat a) (g.search c.1 (pub a)))
  have same (a : Matrix) : put c.2.1 c.1 a c.1 = a := by simp [put]
  simp only [report,same]
  exact alarmBound e rule (fun a => digest e c.1 (pub a)) tree
    (fun a => g.initial c.1 (pub a)) hq ht (fun _ => rfl)
    (fun _ => counts _ _ (lowerFits _ _ _ _ (g.cap _ _))) (fun _ => g.norm _ _)
where
  meanBound {A : Type} (xs : List A) (pos : 0 < xs.length) {f : A → R} {v : R}
      (h : ∀ x, f x ≤ v) : avg xs f ≤ v := by
    have h' := avgLe xs h
    rw [avgConst _ pos] at h'
    exact h'

theorem overflowBound (hq : q ≤ 2^125) (ht : t ≤ 2^104) :
    alarmScore e g ≤ Nat.cast t * badMean e + (Nat.cast (2^918 : Nat) : R)⁻¹ := by
  rw [reportEq]
  have h := avgLe pads.xs fun z => avgLe contexts.xs fun c =>
    avgLe witnesses.xs fun sk => plantedAlarm e z g hq ht c sk
  have pos : 0 < witnesses.xs.length := secretCount
  simp only [setupLaw,avgConst _ pos,avgConst _ posContext,avgConst _ posPads] at *
  exact h

#print axioms alarmEq
#print axioms reportEq
#print axioms plantedAlarm
#print axioms overflowBound
end
end LatticePost.Stream
