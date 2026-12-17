import Space
import PointMass

/-!
Separate the NTT rank obligations in §4 from the probability argument.
The rank hypotheses below require only coordinate choices and injectivity.
The counts of ordered pairs, matrices and narrow output residues are derived.
-/
namespace LatticePost.PointMass
set_option exponentiation.threshold 8000

private theorem oneSide (z : List Bool) (b : Nat) :
    weight b 1 z = b ^ z.count true ∧ weight 1 b z = b ^ z.count false := by
  induction z with
  | nil => simp [weight]
  | cons t z ih =>
    cases t <;> simp [weight, ih.1, ih.2, Nat.pow_succ]

private theorem ignored (p : Prop) [Decidable p] : bit p ≤ 1 := by
  unfold bit; split <;> omega

private theorem recover {p : Prop} [Decidable p] (h : bit p ≠ 0) : p := by
  by_cases hp : p
  · exact hp
  · simp [bit,hp] at h

abbrev Matrix := Tuple 7680 8380417
abbrev Mask (w : Nat) := Tuple 1280 w

variable {w : Nat}

/-- With the second mask fixed, keeping 1280 - 5d coordinates of the first
    suffices to recover it within the indicated pattern. Here true marks a
    common zero of all five difference polynomials. -/
def MaskRank (zeros : Mask w × Mask w → List Bool) : Prop :=
  ∀ z : List Bool, z.length = 256 →
    ∃ keep : Fin (1280 - 5 * z.count true) → Fin 1280,
      ∀ x y u, zeros (x,u) = z → zeros (y,u) = z →
        (∀ i, x (keep i) = y (keep i)) → x = y

/-- For a fixed difference with h nonzero positions, keep 7680 - 6h matrix
    entries and 6h coordinates of the unrounded image difference modulo q.
    Together these must distinguish all matrices. -/
def MatrixRank (b : Box Matrix (Mask w)) : Prop :=
  ∀ p : Mask w × Mask w,
    let k := 6 * (b.zeros p).count false
    ∃ keep : Fin (7680 - k) → Fin 7680, ∃ read : Fin k → Fin 1536,
      ∀ a c : Matrix, (∀ i, a (keep i) = c (keep i)) →
        (∀ j, center (b.image a p.1 (read j) - b.image a p.2 (read j)) =
              center (b.image c p.1 (read j) - b.image c p.2 (read j))) → a = c

private theorem discard (b n k c : Nat) (hk : k ≤ n) :
    b^(n-k) * c * b^k = b^n * c := by
  rw [Nat.mul_right_comm, ← Nat.pow_add, Nat.sub_add_cancel hk]

/-- Project the first mask onto its free coordinates, retaining the second mask.
    The list of pairs includes identical masks. -/
theorem sourceCountAt (width : Nat) (b : Box Matrix (Mask w)) (wide : width ≤ w)
    (uniform : b.draws = (tuples 1280 w).xs) (rankH : MaskRank b.zeros)
    (z : List Bool) :
    total (pairs b.draws) (fun p => bit (b.zeros p = z)) *
      weight (width^5) 1 z ≤ (pairs b.draws).length := by
  by_cases size : z.length = 256
  · obtain ⟨keep, sep⟩ := rankH z size
    let k := 5 * z.count true
    have hk : k ≤ 1280 := by
      have := List.count_le_length (a := true) (l := z)
      unfold k
      omega
    let all := tuples 1280 w
    let code := fun p : Mask w × Mask w => (fun i => p.1 (keep i), p.2)
    have bound := projection (pairs all.xs) (product all all).once
      (fun p => bit (b.zeros p = z)) (fun _ => ignored _)
      (product (tuples (1280-k) w) all) code (by
        rintro ⟨x,u⟩ ⟨y,v⟩ hx hy eq
        have tail : u = v := congrArg Prod.snd eq
        subst v
        have first := sep x y u (recover hx) (recover hy) (fun i =>
          congrFun (congrArg Prod.fst eq) i)
        exact congrArg (fun t => (t,u)) first)
    have price : weight (width^5) 1 z ≤ w^k := by
      rw [(oneSide z (width^5)).1]
      unfold k
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_left wide _
    rw [uniform, pairLength, (tuples 1280 w).size, Nat.pow_two]
    exact Nat.le_trans (Nat.mul_le_mul bound price) (Nat.le_of_eq (discard w 1280 k _ hk))
  · have no (p : Mask w × Mask w) : b.zeros p ≠ z := by
      intro h
      exact size (h ▸ b.size p)
    simp only [bit, if_neg (no _), constant, Nat.mul_zero, Nat.zero_mul, Nat.zero_le]

theorem sourceCount (b : Box Matrix (Mask w)) (wide : 175089 ≤ w)
    (uniform : b.draws = (tuples 1280 w).xs) (rankH : MaskRank b.zeros)
    (z : List Bool) :
    total (pairs b.draws) (fun p => bit (b.zeros p = z)) *
      weight s 1 z ≤ (pairs b.draws).length :=
  sourceCountAt 175089 b wide uniform rankH z

/-- Inside the proximity window, translation by 523776 is injective into
    the 1047553 residues numbered from zero. Outside, the code is arbitrary. -/
private def narrow (x : Int) : Fin 1047553 :=
  ⟨(x + 523776).toNat % 1047553, Nat.mod_lt _ (by decide)⟩

private theorem narrow_inj {x y : Int} (hx : -523776 ≤ x ∧ x ≤ 523776)
    (hy : -523776 ≤ y ∧ y ≤ 523776) (h : narrow x = narrow y) : x = y := by
  have eq := congrArg Fin.val h
  simp only [narrow] at eq
  omega

/-- Count close matrices by projecting them to unrestricted input coordinates
    and the selected output coordinates, each encoded by narrow. -/
theorem matrixCount (b : Box Matrix (Mask w)) (rankH : MatrixRank b)
    (p : Mask w × Mask w) :
    total (tuples 7680 8380417).xs (fun a => closePair (b.image a) p) *
        weight 1 q (b.zeros p) ≤
      (tuples 7680 8380417).xs.length * weight 1 r (b.zeros p) := by
  classical
  let k := 6 * (b.zeros p).count false
  have hk : k ≤ 7680 := by
    have := List.count_le_length (a := false) (l := b.zeros p)
    have := b.size p
    unfold k
    omega
  obtain ⟨keep, read, sep⟩ := rankH p
  let delta := fun (a : Matrix) (i : Fin 1536) =>
    center (b.image a p.1 i - b.image a p.2 i)
  let code := fun a : Matrix => (fun i => a (keep i), fun i => narrow (delta a (read i)))
  let all := tuples 7680 8380417
  have bound := projection all.xs all.once (fun a => closePair (b.image a) p)
    (fun _ => ignored _)
    (product (tuples (7680-k) 8380417) (tuples k 1047553)) code (by
      intro a c ha hc he
      apply sep a c
      · exact fun i => congrFun (congrArg Prod.fst he) i
      · intro j
        unfold closePair at ha hc
        exact narrow_inj ((recover ha) (read j)) ((recover hc) (read j))
          (congrFun (congrArg Prod.snd he) j))
  rw [(oneSide _ q).2, (oneSide _ r).2, (tuples 7680 8380417).size]
  unfold q r
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right (8380417^k) bound)
    (Nat.le_of_eq (discard 8380417 7680 k _ hk))

theorem fromRanks (b : Box Matrix (Mask w)) (wide : 175089 ≤ w)
    (uniform : b.draws = (tuples 1280 w).xs)
    (masks : MaskRank b.zeros) (matrices : MatrixRank b) :
    ProjectionBounds (tuples 7680 8380417).xs b :=
  ⟨sourceCount b wide uniform masks, matrixCount b matrices⟩

/-- §4 with all counting and averaging discharged for the concrete dimensions.
    MaskRank.lean and MatrixRank.lean discharge the coordinate conditions
    for the concrete transform model in expandedPointMass. -/
theorem pointMassFromRanks
    (a : Box Matrix (Mask 524483)) (b : Box Matrix (Mask 262437)) (c : Box Matrix (Mask 175089))
    (ua : a.draws = (tuples 1280 524483).xs) (ub : b.draws = (tuples 1280 262437).xs)
    (uc : c.draws = (tuples 1280 175089).xs)
    (ma : MaskRank a.zeros) (ra : MatrixRank a)
    (mb : MaskRank b.zeros) (rb : MatrixRank b)
    (mc : MaskRank c.zeros) (rc : MatrixRank c)
    (pick : Matrix → Profile) (shift target : Matrix → Image) :
    total (tuples 7680 8380417).xs (chosen a b c pick shift target) * 2^2303 <
      8380417^7680 * (524483^1280 * (262437^1280 * 175089^1280)) := by
  have positive : 0 < (tuples 7680 8380417).xs.length := by
    rw [(tuples 7680 8380417).size]
    exact Nat.pow_pos (by decide)
  have h := pointMass _ positive a b c (fromRanks a (by decide) ua ma ra)
    (fromRanks b (by decide) ub mb rb) (fromRanks c (by decide) uc mc rc) pick shift target
  have ca := (congrArg List.length ua).trans (tuples 1280 524483).size
  have cb := (congrArg List.length ub).trans (tuples 1280 262437).size
  have cc := (congrArg List.length uc).trans (tuples 1280 175089).size
  have productEq {a b c d : Nat} (e : a=b) (f : c=d) : a*c=b*d := by rw [e,f]
  exact Nat.lt_of_lt_of_eq h (productEq (tuples 7680 8380417).size (productEq ca (productEq cb cc)))

#print axioms sourceCountAt
#print axioms sourceCount
#print axioms matrixCount
#print axioms pointMassFromRanks

end LatticePost.PointMass
