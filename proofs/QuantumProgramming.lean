import QuantumAnnouncement

/-!
One adaptive reprogramming. Swap the preexisting table entry and a
fresh independent answer separately in each classical branch. This
permutation acts on a probability space, never on an adversary's state.
-/
namespace LatticePost.Hidden
open Lean.Grind PointMass Classical ClassicalGame ClassicalStep
noncomputable section
attribute [local instance] Semiring.natCast
variable {R X V I M D : Type} {n k l : Nat} [CommRing R] [LinearOrder R] [OrderedRing R]

abbrev Pair (X V : Type) := (X → V) × V

def overrideEntry (h : X → V) (x : X) (v : V) : X → V := put h x v

def swapEntry (x : X) (h : Pair X V) : Pair X V := (overrideEntry h.1 x h.2,h.1 x)

theorem swapTwice (x : X) (h : Pair X V) : swapEntry x (swapEntry x h) = h := by
  apply Prod.ext
  · funext y
    by_cases e : y = x <;> simp [swapEntry,overrideEntry,put,e]
  · simp [swapEntry,overrideEntry,put]

section
omit [LinearOrder R] [OrderedRing R]

theorem rewireTable (ts : Space (Pair X V) l) (x : X) (f : Pair X V → R) :
    sum ts.xs (fun t => f (swapEntry x t)) = sum ts.xs f := by
  have h := permSum (permute (swapEntry x) (swapEntry x) (swapTwice x) (swapTwice x)
    ts.xs ts.once ts.all) f
  simp only [sum,List.map_map] at h
  exact h

theorem relocate (ts : Space (Pair X V) l) (ms : List M) (ds : List D)
    (pt : M → D → X) (s : R) (a : Pair X V → M → D → R)
    (f : (X → V) → (X → V) → M → D → R) :
    sum ts.xs (fun t => sum ms (fun j => sum ds (fun d =>
      s * (a t j d - f t.1 (overrideEntry t.1 (pt j d) t.2) j d)))) =
    sum ts.xs (fun t => sum ms (fun j => sum ds (fun d =>
      s * (a t j d - f (overrideEntry t.1 (pt j d) t.2) t.1 j d)))) := by
  rw [exchange,exchange ts.xs]
  apply congrArg (sum ms)
  funext j
  rw [exchange,exchange ts.xs]
  apply congrArg (sum ds)
  funext d
  have split (u v : R) : s * (u-v) = s*u + -(s*v) := by grind
  simp only [split,sumAdd]
  apply congrArg (_ + ·)
  let g := fun t : Pair X V => -(s * f t.1 (swapEntry (pt j d) t).1 j d)
  refine Eq.trans (rewireTable ts (pt j d) g).symm ?_
  apply congrArg (sum ts.xs)
  funext t
  unfold g
  rw [swapTwice]
  rfl
end

/-- A fixed gate sequence. Each response depends only on the table at
    the address of that basis vector. The mixing gates are common. -/
structure Read (b : Space I n) (R X V : Type) [CommRing R] [LinearOrder R] [OrderedRing R] where
  mix : Gate (coords (R := R) b)
  undo : ∀ v, mix.act (mix.back v) = v
  address : I → X
  respond : V → Call address

variable {b : Space I n}

def lookup (r : Read b R X V) (h : X → V) : Call r.address where
  perm i := (r.respond (h (r.address i))).perm i
  twice := by intro i; rw [(r.respond (h (r.address i))).fixed i,Call.twice]
  fixed := by intro i; exact (r.respond _).fixed i

def compareRead (t : Pair X V) (r : Read b R X V) : Query b R X where
  mix := r.mix
  undo := r.undo
  address := r.address
  ordinary := lookup r t.1
  alternate x := lookup r (overrideEntry t.1 x t.2)
  agree := by intro x i h; simp only [lookup,overrideEntry,put,if_neg h]

def before (u : I → R) (h : X → V) : List (Read b R X V) → I → R
  | [] => u
  | r :: rs => (oracle b (lookup r h)).act (r.mix.act (before u h rs))

theorem unchanged {m : Nat} (xs : Space X m) (u : I → R)
    (t : Pair X V) (rs : List (Read b R X V)) :
    refRun u ((rs.map (compareRead t)).map (slot xs)) = before u t.1 rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [List.map_cons,List.map_cons,refRun,ih]; rfl

theorem changed {m : Nat} (xs : Space X m) (u : I → R)
    (t : Pair X V) (rs : List (Read b R X V)) (x : X) :
    altRun u x ((rs.map (compareRead t)).map (slot xs)) = before u (overrideEntry t.1 x t.2) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [List.map_cons,List.map_cons,altRun,ih]; rfl

structure Instruction (b : Space I n) (R M : Type) [CommRing R] [LinearOrder R] [OrderedRing R] where
  start : I → R
  norm : energy (coords b) start ≤ 1
  reads : List (Read b R Input Seeds)
  branch : I → M
  message : M → Wide.Msg
  event : Oracle → M → Wide.Bundle → Op (coords (R := R) b)

def pairsOfTables := product tables seeds

def outcome (t : Instruction b R M) (prior later : Oracle) (j : M) (d : Wide.Bundle) :=
  probability (t.event later j d) (part t.branch j (before t.start prior t.reads))

def programGap (a : Matrix) (ms : Space M k) (t : Instruction b R M) (s : R) :=
  sum pairsOfTables.xs fun h => sum ms.xs fun j => sum Wide.bundles.xs fun d =>
    s * (outcome t h.1 h.1 j d -
         outcome t h.1 (overrideEntry h.1 (Wide.point a (t.message j) d) h.2) j d)

theorem transportAtom (d e : DecidableEq X) (ds : List D) (f : D → X) (p : Nat)
    (h : @Atom X D d ds f p) : @Atom X D e ds f p := by
  have eq : d = e := Subsingleton.elim _ _
  rw [← eq]
  exact h

/-- Sum over uniform original tables, fresh replacement seeds and fresh
    masks. The event sees the final table, branch and entire draw. -/
theorem programming (a : Matrix) (ms : Space M k) (t : Instruction b R M)
    (s : R) (hs : 0 ≤ s) :
    programGap a ms t s ≤ Nat.cast pairsOfTables.xs.length *
      (Nat.cast Wide.bundles.xs.length +
        s^2 * (Nat.cast (Wide.peak a) * (4 * (Nat.cast t.reads.length : R)^2))) := by
  let pt := fun j => Wide.point a (t.message j)
  unfold programGap
  rw [relocate pairsOfTables ms.xs Wide.bundles.xs (fun j => Wide.point a (t.message j)) s
    (fun h => outcome t h.1 h.1) (outcome t),← copies]
  apply sumLe
  intro h
  have bound := announced addresses ms Wide.bundles.xs t.branch pt (Wide.peak a)
    (fun j => transportAtom _ _ _ _ _ (Wide.atoms a (t.message j))) t.start (t.reads.map (compareRead h))
    t.norm (t.event h.1) s hs
  simp only [unchanged,changed,List.length_map] at bound
  exact bound

/-- Excess over the 1/s part of the error after multiplying by s and
    by the number of table, seed and mask choices. -/
def excess (a : Matrix) (ms : Space M k) (t : Instruction b R M) (s : R) :=
  programGap a ms t s - Nat.cast pairsOfTables.xs.length * Nat.cast Wide.bundles.xs.length

private theorem regroupCost {x l d s p q : R}
    (h : x ≤ l * (d + s^2 * (p * (4*q^2)))) :
    x - l*d ≤ p * (l * (s^2 * (4*q^2))) := by
  have eq : l * (d + s^2 * (p * (4*q^2))) = l*d + p * (l * (s^2 * (4*q^2))) := by grind
  rw [eq] at h
  grind

/-- After normalization, the increase in acceptance in the original
    experiment is at most 1/s + 4 s J² / 2^2301 for positive s. -/
theorem programmingAverage (ms : Space M k) (t : Matrix → Instruction b R M)
    (s : R) (hs : 0 ≤ s) (J : Nat) (schedule : ∀ a, (t a).reads.length = J) :
    sum setups.xs (fun a => excess a ms (t a) s) * Nat.cast (2^2301 : Nat) ≤
      Nat.cast (setups.xs.length * Wide.bundles.xs.length) *
        (Nat.cast pairsOfTables.xs.length * (s^2 * (4 * (Nat.cast J : R)^2))) := by
  refine averaged setups.xs Wide.peak _ _ Wide.averagePeak _ _ ?_ ?_
  · exact OrderedRing.mul_nonneg (natPos _)
      (OrderedRing.mul_nonneg OrderedRing.sq_nonneg
        (OrderedRing.mul_nonneg (by grind) OrderedRing.sq_nonneg))
  · intro a
    rw [← schedule a]
    exact regroupCost (programming a ms (t a) s hs)

#print axioms relocate
#print axioms changed
#print axioms programming
#print axioms programmingAverage
end
end LatticePost.Hidden
