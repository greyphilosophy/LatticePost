import StrongVerdict

/-! Both branches execute a single copy of the same byte strategy, with
    identical measurements, failure behavior, private coins and history. -/
namespace LatticePost.Strong
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame QuantumForgery Stream Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n m r t : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

open Wire
variable (a : Matrix) (rho : Seed) (sk : Witness) (src : Source)

abbrev Judge := History → Payload → Signature → Prop

def run (test : Judge) : Program b R → History → (I → R) → R
  | .stop, _, _ => 0
  | .submit msg s, past, u => killed (test past msg s) (energy (coords b) u)
  | .read op next, past, u => run test next past (rawStep op src u)
  | .see bs lab next, past, u => sum bs.xs fun j => run test (next j) past (part lab j u)
  | .attempt msg next, past, u => avg maskTapes.xs fun x => avg Wide.bundles.xs fun z =>
      let d := (trade msg.idx (x,z)).2
      let m := attemptInput src (publicBytes rho (publicKey sk a)) msg
      let v := rawH src (Wide.point a m d)
      let out := (Wide.honest a (Recovery.secrets sk) (rawExpand src)).check m d v
      killed (enough (maskWord msg.idx) 1280 x ∧ rawBad src v = false)
        (run test (next out) (logReply past msg out) u)

def relationJudge (pub : Ordinary.Public) : Judge :=
  fun past msg s => accepts a (offer a pub src past msg s)

theorem logMap (pub : Ordinary.Public) (past : History) (msg : Payload) (o : Option Signature) :
    (logReply past msg o).map (mark a pub src) =
      record a pub (rawExpand src) (past.map (mark a pub src)) msg o := by
  cases o <;> rfl

theorem reliable (msg : Payload) (d : Wide.Bundle) (past : History)
    (ok : valid a rho (publicKey sk a) src past) :
    let m := attemptInput src (publicBytes rho (publicKey sk a)) msg
    let v := rawH src (Wide.point a m d)
    let out := (Wide.honest a (Recovery.secrets sk) (rawExpand src)).check m d v
    valid a rho (publicKey sk a) src (logReply past msg out) := by
  dsimp only
  generalize h : (Wide.honest a (Recovery.secrets sk) (rawExpand src)).check _ d _ = o
  cases o with
  | none => exact ok
  | some s =>
    have win := (Audit.honestPacket a sk rho src msg d s h).2.2
    intro pair mem
    rcases List.mem_cons.mp mem with eq|old
    · subst pair; exact win
    · exact ok pair old

omit [OrderedRing R] in
theorem killSum (P : Prop) {x y z : R} (h : x ≤ y+z) :
    killed P x ≤ killed P y + killed P z := by
  by_cases p : P
  · simpa only [killed,if_pos p] using h
  · simp only [killed,if_neg p,Semiring.add_zero,Preorder.le_refl]

theorem divide (tree : Program b R) (past : History) (u : I → R)
    (ok : valid a rho (publicKey sk a) src past) :
    let pub := publicKey sk a
    run a rho sk src (fresh a rho pub src) tree past u ≤
      playBytes a rho pub sk src tree (past.map (mark a pub src)) u +
      run a rho sk src (relationJudge a src pub) tree past u := by
  dsimp only
  induction tree generalizing past u with
  | stop => simp only [run,playBytes,Semiring.add_zero,Preorder.le_refl]
  | submit msg s =>
    have pos := positiveEnergy b u
    have alt := alternative a rho (publicKey sk a) src past msg s ok
    simp only [run,playBytes,relationJudge,killed]
    split <;> split <;> split <;> grind
  | read op next ih => rw [run,playBytes,run]; exact ih _ _ ok
  | see bs lab next ih =>
    simp only [run,playBytes,← sumAdd]
    exact sumLe _ fun j => ih j _ _ ok
  | attempt msg next ih =>
    simp only [run,playBytes,← avgAdd]
    refine avgLe _ fun x => avgLe _ fun z => killSum _ ?_
    rw [← logMap]
    exact ih _ _ _ (reliable a rho sk src msg (trade msg.idx (x,z)).2 past ok)

#print axioms logMap
#print axioms reliable
#print axioms divide
end
end LatticePost.Strong
