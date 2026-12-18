import StrongerPost

/-! Uncondition the two independent cell restrictions by an injection.
    This is a statement about two full independent uniform vectors. -/
namespace LatticePost.Completion
open PointMass Transform
open ClassicalGame (prodSum scaleL)
open Classical
noncomputable section
set_option maxHeartbeats 750000
set_option exponentiation.threshold 80000
variable {X Y : Type} {n k N m l : Nat}

theorem subsetSum (a : Space X n) (b : Space Y k) (code : X → Y)
    (inj : ∀ x y, code x = code y → x = y) (f : Y → Nat) (binary : ∀ y, f y ≤ 1) :
    total a.xs (fun x => f (code x)) ≤ total b.xs f := by
  let cost := fun x y => if code x = y then f y else 0
  have le (x : X) : f (code x) ≤ total b.xs (cost x) := by
    simpa only [cost,if_true] using termLe b.xs (cost x) (b.all (code x))
  refine Nat.le_trans (monotone _ le) ?_
  rw [commute a.xs b.xs cost]
  apply monotone
  intro y
  by_cases z : f y = 0
  · simp only [cost,z,ite_self,constant,Nat.mul_zero,Nat.le_refl]
  · have h := binary y
    rw [show f y = 1 by omega]
    apply atMostOne a.xs a.once
    · intro x; unfold cost; split <;> omega
    · intro x x' hx hx'
      have eq (t : X) (hit : cost t y ≠ 0) : code t = y := by
        unfold cost at hit
        split at hit <;> first | assumption | contradiction
      exact inj _ _ ((eq x hx).trans (eq x' hx').symm)

abbrev Two (N : Nat) := Tuple N 8380417 × Tuple N 8380417
def both (N : Nat) := product (tuples N 8380417) (tuples N 8380417)

def block (N m : Nat) := product (tuples N 1023) (tuples N m)
def selected (N m l : Nat) := product (block N m) (restricted N l)

def embed (step mid : Int) (p : (Tuple N 1023 × Tuple N m) × Tuple N 8192 × Tuple N l) :
    Two N :=
  (fun j => (column (p.1.1 j) (p.2.1 j)).castSucc,
   fun j => residue (cell step mid (p.1.2 j) (p.2.2 j)))

theorem embedUnique {step mid : Int} {hi lo : Int → Int}
    (law : ∀ (a : Fin m) (d : Fin l),
      hi (cell step mid a d) = a.val ∧ lo (cell step mid a d) = (d.val : Int)-mid)
    (p q : (Tuple N 1023 × Tuple N m) × Tuple N 8192 × Tuple N l)
    (eq : embed step mid p = embed step mid q) : p = q := by
  have col (j : Fin N) : (p.1.1 j,p.2.1 j) = (q.1.1 j,q.2.1 j) := by
    have e := congrArg Fin.val (congrFun (congrArg Prod.fst eq) j)
    have same : column (p.1.1 j) (p.2.1 j) = column (q.1.1 j) (q.2.1 j) := Fin.ext e
    rw [← columnRound (p.1.1 j) (p.2.1 j),same,columnRound]
  have res (j : Fin N) : p.1.2 j = q.1.2 j ∧ p.2.2 j = q.2.2 j := by
    have e := ClassicalGame.residueSame (congrFun (congrArg Prod.snd eq) j)
    apply cellUnique law
    simp only [cell,Int.emod_emod] at e ⊢
    exact e
  exact Prod.ext (Prod.ext (funext fun j => congrArg Prod.fst (col j))
      (funext fun j => (res j).1))
    (Prod.ext (funext fun j => congrArg Prod.snd (col j)) (funext fun j => (res j).2))

theorem cellRead (step mid : Int) (a : Fin m) (d : Fin l) :
    ((residue (cell step mid a d)).val : Int) = cell step mid a d := by
  simp only [residue,cell,Int.emod_emod]
  omega

def cellSize (N m l : Nat) := ((8380417-1)*(m*l))^N

theorem selectedSize (N m l : Nat) : (selected N m l).xs.length = cellSize N m l := by
  rw [(selected N m l).size,cellSize,show (8380417-1 : Nat) = 1023*8192 by rfl]
  simp only [Nat.mul_pow]
  ac_rfl

theorem bothSize (N : Nat) : (both N).xs.length = 8380417^(2*N) := by
  rw [(both N).size,Nat.mul_comm 2,Nat.pow_mul,Nat.pow_two]

theorem independent {step mid : Int} {hi lo : Int → Int}
    (law : ∀ (a : Fin m) (d : Fin l),
      hi (cell step mid a d) = a.val ∧ lo (cell step mid a d) = (d.val : Int)-mid)
    (pct : Nat) (test : Two N → Prop)
    (pass : ∀ a : Tuple N 1023 × Tuple N m, pct * (restricted N l).xs.length ≤
      1000 * total (restricted N l).xs (fun y => bit (test (embed step mid (a,y))))) :
    pct * cellSize N m l ≤ 1000 * total (both N).xs (fun p => bit (test p)) := by
  have e := subsetSum (selected N m l) (both N) (embed step mid)
    (embedUnique law) (fun p => bit (test p)) (by intro p; dsimp only [bit]; split <;> decide)
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left 1000 e)
  rw [selected,prodSum,scaleL]
  apply Nat.le_trans _ (monotone (block N m).xs pass)
  rw [constant,← selectedSize,(selected N m l).size,(block N m).size,(restricted N l).size]
  exact Nat.le_of_eq (by ac_rfl)

def accept44 (c : Sign44.Challenge) (p : Two 1024) : Prop :=
  Sign44.passes (fun i => (p.2 i).val)
    (Sign44.adjust (fun r j => (p.1 (Sign44.output r j)).val) c)

def accept65 (c : ClassicalGame.Challenge) (p : Two 1536) : Prop :=
  ClassicalGame.passes (fun i => (p.2 i).val)
    (ClassicalGame.adjust (fun r j => (p.1 (Transform.output r j)).val) c)

private theorem combine {p d q n C s : Nat} (size : d*n < 1000*C)
    (keep : p*C ≤ 1000*s) (margin : q*1000 ≤ p*d) : q*n ≤ 1000*s := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000 by decide)
  calc
    _ = q*1000*n := by ac_rfl
    _ ≤ p*d*n := Nat.mul_le_mul_right _ margin
    _ = p*(d*n) := by ac_rfl
    _ ≤ p*(1000*C) := Nat.mul_le_mul_left _ (Nat.le_of_lt size)
    _ = 1000*(p*C) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ keep

theorem independent44 (c : Sign44.Challenge) (nd : (c.val.map Prod.fst).Nodup) :
    287 * (both 1024).xs.length ≤
    1000 * total (both 1024).xs (fun p => bit (accept44 c p)) := by
  have keep : 670 * cellSize 1024 44 190307 ≤
      1000 * total (both 1024).xs (fun p => bit (accept44 c p)) := by
    apply independent cell44
    intro a
    simp only [accept44,embed,cellRead]
    exact Variance.strong44 a.1 a.2 c nd
  rw [bothSize]
  exact combine cells44 keep (by decide)

theorem independent65 (c : ClassicalGame.Challenge) (nd : (c.val.map Prod.fst).Nodup) :
    257 * (both 1536).xs.length ≤
    1000 * total (both 1536).xs (fun p => bit (accept65 c p)) := by
  have keep : 816 * cellSize 1536 16 523383 ≤
      1000 * total (both 1536).xs (fun p => bit (accept65 c p)) := by
    apply independent cell65
    intro a
    simp only [accept65,embed,cellRead]
    exact Variance.strong65 a.1 a.2 c nd
  rw [bothSize]
  exact combine cells65 keep (by decide)

#print axioms embedUnique
#print axioms independent
#print axioms independent44
#print axioms independent65
end
end LatticePost.Completion
