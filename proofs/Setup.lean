import Classical
import Translation

/-!
Concrete mask and commitment distributions for the classical theorem.
Use one independent offset vector per profile and ignore the two unused vectors.
This gives all adaptive histories the same finite denominator.
-/
namespace LatticePost.ClassicalGame
open PointMass Transform
set_option exponentiation.threshold 8000
noncomputable section
open Classical

abbrev Digest := Tuple 64 256
abbrev Digits := Tuple 1536 16
abbrev Input := Digest × Digits
abbrev Oracle := Table Input Seeds
abbrev Draws := Mask 524483 × Mask 262437 × Mask 175089

/-- Allow an arbitrary digest and arbitrary lower endpoints. This includes
    all framed messages and does not assume collision resistance. -/
structure Request where
  profile : Profile
  lo : Vec 1280
  mu : Digest

def draws := product (tuples 1280 524483) (product (tuples 1280 262437) (tuples 1280 175089))
def seeds := tuples 48 256
def setups := tuples 7680 8380417

def encode (v : Image) : Digits :=
  fun j => ⟨(high (v j)).toNat, by unfold high; omega⟩

def input (a : Matrix) (msg : Request) (d : Draws) : Input :=
  (msg.mu, match msg.profile with
    | .bytes160 => encode (image a (draw msg.lo d.1))
    | .bytes320 => encode (image a (draw msg.lo d.2.1))
    | .bytes413 => encode (image a (draw msg.lo d.2.2)))

def target (x : Input) : Image := fun j => (x.2 j).val

def massAt (a : Matrix) (msg : Request) (x : Input) : Nat :=
  total draws.xs (fun d => bit (input a msg d = x))

def requested (a : Matrix) (msg : Request) (x : Input) : Nat :=
  selected (fun _ => msg.profile) (fun _ => msg.lo) (fun _ => target x) a

theorem encodeHit (v : Image) (x : Input) (h : encode v = x.2) :
    ∀ i, high (v i) = target x i := by
  intro i
  have eq := congrArg Fin.val (congrFun h i)
  simp only [encode,high] at eq
  unfold target high
  omega

theorem massAtLe (a : Matrix) (msg : Request) (x : Input) :
    massAt a msg x ≤ requested a msg x := by
  let one := fun (d : Mask 524483) =>
    bit (∀ i, high (image a (draw msg.lo d) i) = target x i)
  let two := fun (d : Mask 262437) =>
    bit (∀ i, high (image a (draw msg.lo d) i) = target x i)
  let three := fun (d : Mask 175089) =>
    bit (∀ i, high (image a (draw msg.lo d) i) = target x i)
  have bound (d : Draws) : bit (input a msg d = x) ≤
      match msg.profile with
      | .bytes160 => one d.1
      | .bytes320 => two d.2.1
      | .bytes413 => three d.2.2 := by
    by_cases e : input a msg d = x
    · have key := congrArg Prod.snd e
      cases ht : msg.profile <;> simp only [input, ht] at key <;>
        simp only [one, two, three, bit, if_pos e, if_pos (encodeHit _ x key), Nat.le_refl]
    · simp [bit,e]
  apply Nat.le_trans (monotone draws.xs bound)
  unfold draws requested selected
  have swap (l m n : Nat) : l*(m*n) ≤ n*(l*m) := by apply Nat.le_of_eq; ac_rfl
  cases msg.profile <;>
    simp only [prodSum, constant, (tuples 1280 524483).size, (tuples 1280 262437).size,
      (tuples 1280 175089).size, ← scaleL]
  · rw [(product (tuples 1280 262437) (tuples 1280 175089)).size]
    exact Nat.le_of_eq (Nat.mul_comm _ _)
  · exact swap _ _ _
  · exact swap _ _ _

/-- Even over infinitely many possible endpoint vectors, a nonempty bounded
    set of natural hit counts has a maximum. -/
theorem boundedMaximum {A : Type} (f : A → Nat) (n : Nat) (h : ∀ a, f a ≤ n)
    (a : A) : ∃ m, ∀ i, f i ≤ f m := by
  induction n with
  | zero => exact ⟨a, fun i => Nat.le_trans (h i) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases found : ∃ x, f x = n+1
    · obtain ⟨m,hm⟩ := found
      exact ⟨m, fun i => hm.symm ▸ h i⟩
    · apply ih
      intro i
      have ne : f i ≠ n+1 := fun e => found ⟨i,e⟩
      have := h i
      omega

private theorem maxHit (a : Matrix) :
    ∃ z : Request × Input, ∀ msg x, massAt a msg x ≤ massAt a z.1 z.2 := by
  let dummy : Request × Input := (⟨.bytes160,fun _ => 0,fun _ => 0⟩,fun _ => 0,fun _ => 0)
  obtain ⟨z,hz⟩ := boundedMaximum (fun z : Request × Input => massAt a z.1 z.2)
    (draws.xs.length * 1) (fun _ => boundSum _ _ _ (fun _ => by unfold bit; split <;> omega)) dummy
  exact ⟨z,fun msg x => hz (msg,x)⟩

def worst (a : Matrix) := Classical.choose (maxHit a)
def peak (a : Matrix) := massAt a (worst a).1 (worst a).2

theorem peakBound (a : Matrix) (msg : Request) : Atom draws.xs (input a msg) (peak a) :=
  Classical.choose_spec (maxHit a) msg


/-- Retain the actual square-root bound in the draft, before rounding it up
    to a power of two. The ratio e² is (3*num)/den from PointMass.lean. -/
theorem averagePeak :
    (total setups.xs peak)^2 * den ≤ (setups.xs.length*draws.xs.length)^2 * (3*num) := by
  let a := box 524483 (by decide)
  let b := box 262437 (by decide)
  let c := box 175089 (by decide)
  have lengthBox {w : Nat} (hw : 0 < w) : (box w hw).draws.length = w^1280 :=
    (tuples 1280 w).size
  have len : draws.xs.length = a.draws.length*(b.draws.length*c.draws.length) := by
    unfold a b
    rw [lengthBox,lengthBox,lengthBox,draws.size]
  have inst {w : Nat} (pos : 0 < w) (wide : 175089 ≤ w) (lt : w ≤ 8380417) :
      ProjectionBounds setups.xs (box w pos) :=
    fromRanks _ wide (show (box w pos).draws = (tuples 1280 w).xs from rfl)
      (maskRank lt) (matrixRank pos)
  rw [len]
  apply threeProfiles _ _ _ _ _ _ (proximity a) (proximity b) (proximity c) _
    (closeTotal _ a (inst _ (by decide) (by decide)))
    (closeTotal _ b (inst _ (by decide) (by decide)))
    (closeTotal _ c (inst _ (by decide) (by decide)))
  intro key
  let msg := (worst key).1
  let x := (worst key).2
  apply Nat.le_trans (Nat.pow_le_pow_left (massAtLe key msg x) 2)
  unfold requested
  rw [selectedEq]
  exact selectedSquare a b c _ _ _ key

/-- Updating one coordinate also works when the space depends on the index. -/
def replaceAt {A : Type} {B : A → Type} [DecidableEq A] (t : ∀ i, B i)
    (i : A) (v : B i) : ∀ j, B j :=
  fun j => if h : i = j then h ▸ v else t j

/-- Existence of a finite uniform product, including unequal mask widths. -/
theorem productsExist {A : Type} {B : A → Type} [DecidableEq A] {n : Nat} {m : A → Nat}
    (dom : Space A n) (cod : ∀ i, Space (B i) (m i)) (z : ∀ i, B i) :
    ∃ size, 0 < size ∧ Nonempty (Space ((i : A) → B i) size) := by
  have cover (xs : List A) : ∃ ts : List ((i : A) → B i), ∀ h : (i : A) → B i,
      ∃ g ∈ ts, ∀ x ∈ xs, g x = h x := by
    induction xs with
    | nil => exact ⟨[z],fun _ => ⟨_, List.mem_singleton_self _,by simp⟩⟩
    | cons i xs ih =>
      obtain ⟨ts,ih⟩ := ih
      refine ⟨ts.flatMap (fun t => (cod i).xs.map (fun v => replaceAt t i v)), ?_⟩
      intro h
      obtain ⟨g,hg,same⟩ := ih h
      refine ⟨replaceAt g i (h i),
        List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨h i,(cod i).all _,rfl⟩⟩,?_⟩
      intro j hj
      by_cases e : j = i
      · subst j; simp [replaceAt]
      · simp [replaceAt,Ne.symm e,same _ ((List.mem_cons.mp hj).resolve_left e)]
  have trim (ts : List ((i : A) → B i)) :
      ∃ ys : List ((i : A) → B i), ys.Nodup ∧ ∀ t ∈ ts, t ∈ ys := by
    induction ts with
    | nil => exact ⟨[],by simp⟩
    | cons t ts ih =>
      obtain ⟨ys,nd,all⟩ := ih
      by_cases mem : t ∈ ys
      · exact ⟨ys,nd, fun a ha => (List.mem_cons.mp ha).elim (fun e => e.symm ▸ mem) (all a)⟩
      · exact ⟨t::ys,List.nodup_cons.mpr ⟨mem,nd⟩, fun a ha =>
          List.mem_cons.mpr ((List.mem_cons.mp ha).imp_right (all a))⟩
  obtain ⟨ts,covers⟩ := cover dom.xs
  obtain ⟨ys,nd,all⟩ := trim ts
  have full (h : (i : A) → B i) : h ∈ ys := by
    obtain ⟨g,hg,e⟩ := covers h
    have same : g = h := funext fun i => e i (dom.all i)
    exact same ▸ all _ hg
  refine ⟨ys.length,?_,⟨⟨ys,rfl,nd,full⟩⟩⟩
  have hh := full z
  cases ys <;> simp_all only [List.not_mem_nil, List.length_cons,Nat.zero_lt_succ]

/-- Existence of a full uniform random table. This construction is used only
    to define the finite probability space. Neither player lists the tables. -/
theorem tablesExist {A B : Type} [DecidableEq A] {n m : Nat}
    (dom : Space A n) (cod : Space B m) (z : B) :
    ∃ size, 0 < size ∧ Nonempty (Space (Table A B) size) :=
  productsExist (B := fun _ => B) (m := fun _ => m) dom (fun _ => cod) (fun _ => z)

private theorem oracleExists : ∃ n, 0 < n ∧ Nonempty (Space Oracle n) :=
  tablesExist (product (tuples 64 256) (tuples 1536 16)) seeds (fun _ => 0)

def tableCount := Classical.choose oracleExists
def tables : Space Oracle tableCount :=
  Classical.choice (Classical.choose_spec oracleExists).2
theorem tablePositive : 0 < tableCount := (Classical.choose_spec oracleExists).1

#print axioms averagePeak
#print axioms tablePositive


/-- Every fixed test has the same (positive) sample count. -/
def tapes (t : Nat) := ways draws.xs seeds.xs t
def population (t : Nat) := setups.xs.length * (tableCount * tapes t)
def charge (q t : Nat) := t * (2*q+t)

theorem drawsPositive : 0 < draws.xs.length := by
  rw [draws.size]
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

theorem populationPositive (t : Nat) : 0 < population t := by
  have a : 0 < setups.xs.length := by rw [setups.size]; exact Nat.pow_pos (by decide)
  have v : 0 < seeds.xs.length := by rw [seeds.size]; exact Nat.pow_pos (by decide)
  exact Nat.mul_pos a (Nat.mul_pos tablePositive (Nat.pow_pos (Nat.mul_pos drawsPositive v)))

/-- Counts of all successful tests, including the draw of the expanded matrix. -/
def wins {O : Type} (s : Matrix → Step Input Seeds Draws Request O)
    (p : Matrix → Play Input Seeds Request O) (t : Nat) :=
  total setups.xs fun a => total tables.xs (score draws.xs seeds.xs (s a) (p a) t)

theorem winsLe {O : Type} (s : Matrix → Step Input Seeds Draws Request O)
    (p : Matrix → Play Input Seeds Request O) (q t : Nat) (fit : ∀ a, Fits (p a) q t) :
    wins s p t ≤ population t := by
  unfold population
  apply boundSum
  intro a
  apply Nat.le_trans (boundSum tables.xs _ (tapes t) (fun h => scoreLe _ _ _ _ _ _ (fit a) h))
  exact Nat.le_of_eq (congrArg (· * tapes t) tables.size)

private theorem normalize {u d l k e z n : Nat} (pos : 0 < d)
    (localSum : u*d ≤ l*k) (average : l^2*z ≤ (n*d)^2*e) :
    u^2*z ≤ (n*k)^2*e := by
  apply Nat.le_of_mul_le_mul_right (c := d^2) _ (Nat.pow_pos pos)
  calc
    _ = (u*d)^2*z := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ (l*k)^2*z := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left localSum _)
    _ = (l^2*z)*k^2 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ ((n*d)^2*e)*k^2 := Nat.mul_le_mul_right _ average
    _ = _ := by rw [Nat.mul_pow,Nat.mul_pow]; ac_rfl

/-- Squared and cross-multiplied form of T(2Q+T)e. The point function is
    fixed by the actual profile, mask law and NTT, not an entropy premise. -/
theorem freshAverage {O : Type} (r : Matrix → Rules Input Seeds Draws Request O)
    (points : ∀ a, (r a).point = input a)
    (p : Matrix → Play Input Seeds Request O) (q t : Nat) (fit : ∀ a, Fits (p a) q t) :
    gap (wins (fun a => real (r a)) p t) (wins (fun a => fresh (r a)) p t) ^ 2 * den ≤
      (population t * charge q t)^2 * (3*num) := by
  unfold population
  rw [Nat.mul_assoc setups.xs.length]
  apply normalize drawsPositive _ averagePeak
  unfold wins
  apply Nat.le_trans (Nat.mul_le_mul_right _ (gapSum _ _ _))
  rw [scale,scale]
  apply monotone
  intro a
  have h := fixedSetup tables seeds draws.xs (r a) (peak a)
    (by rw [points]; exact peakBound a) (p a) q t (fit a)
  apply Nat.le_trans h
  have reorder (i j k l : Nat) : i*(j*(k*l)) = l*(i*j*k) := by ac_rfl
  exact Nat.le_of_eq (reorder tableCount (tapes t) (charge q t) (peak a))

#print axioms freshAverage
#print axioms populationPositive

end
end LatticePost.ClassicalGame
