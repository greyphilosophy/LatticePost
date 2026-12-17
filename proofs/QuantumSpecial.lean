import QuantumComparison

/-! Two consequences. Exact key-only forwarding without signing, and one
    decision advantage after independent finite auxiliary sampling. -/
namespace LatticePost.QuantumForgery
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Bounds Adaptive
open Wide.ForgeryGame
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X : Type} {n k : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

variable {q t : Nat}

/-- No attempts. Equality holds before averaging, for any table, lift,
    starting state and public key. No decision assumption is involved. -/
theorem direct (a : Matrix) (p : Ordinary.Public) (f : Expand) (d : DigestFn)
    (act : Wide.Action) (col : Relation) (tree : SearchQ b R) (fit : Within q 0 tree)
    (h : Oracle) (u : I → R) :
    runQ a p f d act tree [] h u =
      eval (ordinary a p f d) h (client a col f d (forward a p f d) tree [] []) u := by
  induction tree generalizing q u with
  | stop => rw [runQ,client,eval]
  | submit m s =>
    rw [runQ,client,eval]
    have eq := lastSplit a p f d [] [] m s h (fun _ _ => rfl) (energy (coords b) u)
    simp only [witness,atCommitment,List.filterMap_nil,matchDigest,List.find?_nil,Option.map_none,collision,value,
      Semiring.add_zero] at eq
    exact eq
  | read r next ih =>
    rw [Within] at fit
    rw [runQ,client,eval,routeEq]
    exact ih fit.2 _
  | see bs lab next ih =>
    rw [Within] at fit
    rw [runQ,client,eval]
    apply congrArg (sum bs.xs)
    funext j
    exact ih j (fit j) _
  | attempt m next ih => rw [Within] at fit; omega

theorem noSigning (g : Case b R q 0) : lp g = structured (rounded g) := by
  apply congrArg (avg (tuples 2816 9).xs)
  funext x
  apply congrArg (avg setups.xs)
  funext a
  let p := publicKey x a
  let act := real (Wide.honest a (Recovery.secrets x) g.expand)
  have same (v : Ordinary.Coins) :
      (avg tables.xs fun h =>
        eval (ordinary a p g.expand (g.digest a p)) h (reader g a p v) (g.start a p)) =
      lpAt g x a := by
    apply congrArg (avg tables.xs)
    funext h
    exact (direct a p g.expand (g.digest a p) act (Ordinary.liftKey p v) _
      (g.budget a p) h (g.start a p)).symm
  change lpAt g x a = keyOnly g a p
  simp only [keyOnly,same,avgConst _ coinCount]

/- The auxiliary sample chooses the public functions and a strategy
    before key generation. Use the same distribution in both worlds. -/
variable (xs : List X) (env : X → Case b R q t)

def mixture (a : Matrix) (col : Relation) : R :=
  avg xs fun x => pairedTest (env x) a col

theorem structuredMix :
    structured (mixture xs env) = avg xs (fun x => structured (pairedTest (env x))) := by
  unfold structured mixture
  rw [avgSwap xs]
  apply congrArg (avg (tuples 2816 9).xs)
  funext sk
  exact avgSwap _ _ _

theorem uniformMix :
    uniform (mixture xs env) = avg xs (fun x => uniform (pairedTest (env x))) := by
  unfold uniform mixture
  rw [avgSwap xs]
  apply congrArg (avg setups.xs)
  funext a
  exact avgSwap _ _ _

theorem averaged (nonempty : 0 < xs.length) (hq : q ≤ 2^125) (ht : t ≤ 2^104) :
    (avg xs fun x => lp (env x)) ≤
      (avg xs fun x => structured (rounded (env x))) + 2 * advantage (mixture xs env) +
      (avg xs fun x => uniform (pairScore (env x))) + (Nat.cast (2^918 : Nat) : R)⁻¹ := by
  have r := avgLe xs (fun x => replacement (env x) hq ht)
  rw [avgAdd,avgConst _ nonempty] at r
  have h : (avg xs fun x => uniform (fullScore (env x))) =
      (avg xs fun x => uniform (pairScore (env x))) +
      (avg xs fun x => uniform (rounded (env x))) := by
    rw [Semiring.add_comm,← avgAdd]
    exact congrArg (avg xs) (funext fun x => uniformSplit (env x))
  apply QuantumBudget.paired r h _ _ (advantageBound (mixture xs env))
  · rw [structuredMix,← avgMul]
    simp only [structuredPair,avgSub,avgAdd,avgConst _ nonempty]
  · rw [uniformMix,← avgMul]
    simp only [uniformPair,avgSub,avgAdd,avgConst _ nonempty]

#print axioms direct
#print axioms noSigning
#print axioms structuredMix
#print axioms uniformMix
#print axioms averaged
end
end LatticePost.QuantumForgery
