import Sign44

/-! Counting close pairs for the four-row, four-column parameter set.
The two coordinate separation hypotheses below are proved in Rank44. -/

namespace LatticePost.Sign44
open PointMass
open scoped Lean.Grind
noncomputable section

set_option exponentiation.threshold 8000

def q : Nat := 8380417^4
def r : Nat := 380929^4

theorem digitDistance (x y : Int) (h : high x = high y) :
    -190464 ≤ center (x-y) ∧ center (x-y) ≤ 190464 := by
  unfold high at h
  let a := (x % 8380417 + 95231) / 190464
  let b := (y % 8380417 + 95231) / 190464
  have cases44 : a = b ∨ a = b+44 ∨ b = a+44 := by unfold a b; omega
  unfold a b at cases44
  unfold center
  rcases cases44 with hh|hh|hh <;> omega

variable {X : Type}

/-- Number of draws having the selected high digits after an arbitrary translation. -/
noncomputable def mass (xs : List X) (image : X → Image) (shift target : Image) : Nat := by
  classical
  exact total xs (fun x => bit (∀ k, high (image x k + shift k) = target k))

noncomputable def closePair (image : X → Image) (p : X × X) : Nat := by
  classical
  exact bit (∀ k, -190464 ≤ center (image p.1 k - image p.2 k) ∧
    center (image p.1 k - image p.2 k) ≤ 190464)

/-- One bound works simultaneously for every translated box and target.
    The right side can be averaged over matrices without summing over messages. -/
theorem translated (xs : List X) (image : X → Image) (shift target : Image) :
    mass xs image shift target ^ 2 ≤ total (pairs xs) (closePair image) := by
  classical
  unfold mass
  rw [squaredHits]
  apply monotone
  intro p
  simp only [closePair, bit]
  split <;> rename_i h
  · split <;> rename_i g
    · have near : ∀ k, -190464 ≤ center (image p.1 k - image p.2 k) ∧
          center (image p.1 k - image p.2 k) ≤ 190464 := by
        intro k
        have hd := digitDistance _ _ ((h k).trans (g k).symm)
        have cancel : image p.1 k + shift k - (image p.2 k + shift k) =
            image p.1 k - image p.2 k := by omega
        rw [cancel] at hd
        exact hd
      simp [near]
    · simp
  · simp

variable {K : Type}

/-- One profile, with a fixed list of uniform offset draws, its unrounded
    linear images and the common-zero patterns of offset differences. -/
structure Box (K X : Type) where
  draws : List X
  positive : 0 < draws.length
  image : K → X → Image
  zeros : X × X → List Bool
  size : ∀ p, (zeros p).length = 256

noncomputable def proximity (b : Box K X) (k : K) :=
  total (pairs b.draws) (closePair (b.image k))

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

variable {w : Nat}

/-- With the second mask fixed, keeping 1024 - 4d coordinates of the first
    suffices to recover it within the indicated pattern. Here true marks a
    common zero of all four difference polynomials. -/
def MaskRank (zeros : Mask w × Mask w → List Bool) : Prop :=
  ∀ z : List Bool, z.length = 256 →
    ∃ keep : Fin (1024 - 4 * z.count true) → Fin 1024,
      ∀ x y u, zeros (x,u) = z → zeros (y,u) = z →
        (∀ i, x (keep i) = y (keep i)) → x = y

/-- For a fixed difference with h nonzero positions, keep 4096 - 4h matrix
    entries and 4h coordinates of the unrounded image difference modulo q.
    Together these must distinguish all matrices. -/
def MatrixRank (b : Box Matrix (Mask w)) : Prop :=
  ∀ p : Mask w × Mask w,
    let k := 4 * (b.zeros p).count false
    ∃ keep : Fin (4096 - k) → Fin 4096, ∃ read : Fin k → Fin 1024,
      ∀ a c : Matrix, (∀ i, a (keep i) = c (keep i)) →
        (∀ j, center (b.image a p.1 (read j) - b.image a p.2 (read j)) =
              center (b.image c p.1 (read j) - b.image c p.2 (read j))) → a = c

private theorem discard (b n k c : Nat) (hk : k ≤ n) :
    b^(n-k) * c * b^k = b^n * c := by
  rw [Nat.mul_right_comm, ← Nat.pow_add, Nat.sub_add_cancel hk]

/-- Project the first mask onto its free coordinates, retaining the second mask.
    The list of pairs includes identical masks. -/
theorem sourceCountAt (width : Nat) (b : Box Matrix (Mask w)) (wide : width ≤ w)
    (uniform : b.draws = (tuples 1024 w).xs) (rankH : MaskRank b.zeros)
    (z : List Bool) :
    total (pairs b.draws) (fun p => bit (b.zeros p = z)) *
      weight (width^4) 1 z ≤ (pairs b.draws).length := by
  by_cases size : z.length = 256
  · obtain ⟨keep, sep⟩ := rankH z size
    let k := 4 * z.count true
    have hk : k ≤ 1024 := by
      have := List.count_le_length (a := true) (l := z)
      unfold k
      omega
    let all := tuples 1024 w
    let code := fun p : Mask w × Mask w => (fun i => p.1 (keep i), p.2)
    have bound := projection (pairs all.xs) (product all all).once
      (fun p => bit (b.zeros p = z)) (fun _ => ignored _)
      (product (tuples (1024-k) w) all) code (by
        rintro ⟨x,u⟩ ⟨y,v⟩ hx hy eq
        have tail : u = v := congrArg Prod.snd eq
        subst v
        have first := sep x y u (recover hx) (recover hy) (fun i =>
          congrFun (congrArg Prod.fst eq) i)
        exact congrArg (fun t => (t,u)) first)
    have price : weight (width^4) 1 z ≤ w^k := by
      rw [(oneSide z (width^4)).1]
      unfold k
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_left wide _
    rw [uniform, pairLength, (tuples 1024 w).size, Nat.pow_two]
    exact Nat.le_trans (Nat.mul_le_mul bound price) (Nat.le_of_eq (discard w 1024 k _ hk))
  · have no (p : Mask w × Mask w) : b.zeros p ≠ z := by
      intro h
      exact size (h ▸ b.size p)
    simp only [bit, if_neg (no _), constant, Nat.mul_zero, Nat.zero_mul, Nat.zero_le]

private def narrow (x : Int) : Fin 380929 :=
  ⟨(x + 190464).toNat % 380929, Nat.mod_lt _ (by decide)⟩

private theorem narrow_inj {x y : Int} (hx : -190464 ≤ x ∧ x ≤ 190464)
    (hy : -190464 ≤ y ∧ y ≤ 190464) (h : narrow x = narrow y) : x = y := by
  have eq := congrArg Fin.val h
  simp only [narrow] at eq
  omega

/-- Count close matrices by projecting them to unrestricted input coordinates
    and the selected output coordinates, each encoded by narrow. -/
theorem matrixCount (b : Box Matrix (Mask w)) (rankH : MatrixRank b)
    (p : Mask w × Mask w) :
    total (tuples 4096 8380417).xs (fun a => closePair (b.image a) p) *
        weight 1 q (b.zeros p) ≤
      (tuples 4096 8380417).xs.length * weight 1 r (b.zeros p) := by
  classical
  let k := 4 * (b.zeros p).count false
  have hk : k ≤ 4096 := by
    have := List.count_le_length (a := false) (l := b.zeros p)
    have := b.size p
    unfold k
    omega
  obtain ⟨keep, read, sep⟩ := rankH p
  let delta := fun (a : Matrix) (i : Fin 1024) =>
    center (b.image a p.1 i - b.image a p.2 i)
  let code := fun a : Matrix => (fun i => a (keep i), fun i => narrow (delta a (read i)))
  let all := tuples 4096 8380417
  have bound := projection all.xs all.once (fun a => closePair (b.image a) p)
    (fun _ => ignored _)
    (product (tuples (4096-k) 8380417) (tuples k 380929)) code (by
      intro a c ha hc he
      apply sep a c
      · exact fun i => congrFun (congrArg Prod.fst he) i
      · intro j
        unfold closePair at ha hc
        exact narrow_inj ((recover ha) (read j)) ((recover hc) (read j))
          (congrFun (congrArg Prod.snd he) j))
  rw [(oneSide _ q).2, (oneSide _ r).2, (tuples 4096 8380417).size]
  unfold q r
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right (8380417^k) bound)
    (Nat.le_of_eq (discard 8380417 4096 k _ hk))

#print axioms translated
#print axioms sourceCountAt
#print axioms matrixCount

end
end LatticePost.Sign44
