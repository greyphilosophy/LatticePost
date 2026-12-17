import Solver

/-! Optional idealization in the last paragraph of §8. It is separate
    from the fork inequality, which works for arbitrary expansion maps. -/
namespace LatticePost.Fork
open ClassicalGame PointMass ClassicalStep
open Classical
noncomputable section
open Transform Bounds Forgery
set_option exponentiation.threshold 30000

namespace Ideal

/-- Pascal's recurrence. No computation of the full output space is needed. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n (k+1) + choose n k

abbrev Word := List (Option Bool)

def weight : Word → Nat
  | [] => 0
  | none::xs => weight xs
  | some _::xs => weight xs + 1

def column (s : Option Bool) (xs : List Word) := xs.map (s :: ·)

def words : Nat → Nat → List Word
  | 0, 0 => [[]]
  | 0, _+1 => []
  | n+1, 0 => column none (words n 0)
  | n+1, k+1 => column none (words n (k+1)) ++
      (column (some false) (words n k) ++ column (some true) (words n k))

theorem count (n k : Nat) : (words n k).length = 2^k * choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [words,choose]
  | succ n ih =>
    cases k with
    | zero => simp [words,column,ih,choose]
    | succ k =>
      simp only [words,column,List.length_append,List.length_map,ih,choose,Nat.mul_add]
      rw [Nat.pow_succ,Nat.mul_right_comm (2^k) 2 (choose n k),Nat.mul_two (2^k * choose n k)]

theorem member (n k : Nat) (w : Word) :
    w ∈ words n k ↔ w.length = n ∧ weight w = k := by
  induction n generalizing k w with
  | zero => cases k <;> cases w <;> simp [words,weight]
  | succ n ih =>
    cases w with
    | nil => cases k <;> simp [words,column]
    | cons s w =>
      cases s with
      | none => cases k <;> simp [words,column,ih,weight]
      | some v => cases v <;> cases k <;> simp [words,column,ih,weight]

private theorem onceColumn (s : Option Bool) (xs : List Word) (nd : xs.Nodup) :
    (column s xs).Nodup := by
  apply List.pairwise_map.mpr
  exact nd.imp (fun ne eq => ne (List.cons.inj eq).2)

private theorem apart {s t : Option Bool} (ne : s ≠ t) (xs ys : List Word)
    (x : Word) (hx : x ∈ column s xs) (y : Word) (hy : y ∈ column t ys) : x ≠ y := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
  exact fun e => ne (List.cons.inj e).1

theorem once (n k : Nat) : (words n k).Nodup := by
  induction n generalizing k with
  | zero => cases k <;> simp [words]
  | succ n ih =>
    cases k with
    | zero => exact onceColumn _ _ (ih _)
    | succ k =>
      rw [words,List.nodup_append,List.nodup_append]
      refine ⟨onceColumn _ _ (ih _),⟨onceColumn _ _ (ih _),onceColumn _ _ (ih _),
        apart (by decide) _ _⟩,?_⟩
      intro x hx y hy
      cases List.mem_append.mp hy with
      | inl h => exact apart (by decide) _ _ _ hx _ h
      | inr h => exact apart (by decide) _ _ _ hx _ h

abbrev Output := {w : Word // w ∈ words 256 49}

def outputs : Space Output (2^49 * choose 256 49) where
  xs := (words 256 49).attach
  size := by rw [List.length_attach,count]
  all := List.mem_attach _
  once := by
    have nd : ((words 256 49).attach.map (fun w => w.val)).Nodup := by
      rw [show (fun w : Output => w.val) = (fun w => id w.val) from rfl,List.attach_map_val,
        List.map_id]
      exact once _ _
    exact (List.pairwise_map.mp nd).imp (fun ne e => ne (congrArg Subtype.val e))

variable {V Y : Type} {m d n : Nat}

private theorem distinctCells (ys : Space Y d) (fs : Space (Table V Y) n)
    (u v : V) (ne : u ≠ v) :
    total fs.xs (fun f => collide f u v) * d = n := by
  have perm := reindex (product fs ys) (exchange v) (exchange v)
    (exchange_twice v) (exchange_twice v) (fun p => collide p.1 u v)
  rw [prodSum,prodSum] at perm
  have one (f : Table V Y) :
      total ys.xs (fun y => collide (put f v y) u v) = 1 := by
    simpa [collide,put,ne] using single ys (f u) (fun _ => 1)
  simp only [exchange,one,constant,fs.size,ys.size,Nat.mul_one,← scaleL] at perm
  exact (Nat.mul_comm _ _).trans perm.symm

/-- For a uniformly random map on m seeds with d possible outputs,
    the collision probability is (d + m - 1)/(m d). The diagonal
    (equal seeds) contributes d after the common scaling. -/
theorem idealPairs (vs : Space V m) (ys : Space Y d) (fs : Space (Table V Y) n)
    (pos : 0 < d) :
    total fs.xs (pairsEqual vs) * d = n * m * (d + (m-1)) := by
  have row (u : V) :
      total fs.xs (fun f => total vs.xs (collide f u)) * d = n * (d + (m-1)) := by
    rw [commute,scale]
    have cell (v : V) :
        total fs.xs (fun f => collide f u v) * d =
          bit (u = v) * (n * (d-1)) + n := by
      by_cases e : u = v
      · subst v
        simp only [collide,bit,if_true,constant,fs.size,Nat.mul_one,Nat.one_mul]
        rw [← Nat.mul_succ,show (d-1).succ = d by omega]
      · rw [distinctCells ys fs u v e]
        simp [bit,e]
    have mp : 0 < m := by
      have mem := vs.all u
      have p : 0 < vs.xs.length := List.length_pos_of_mem mem
      rwa [vs.size] at p
    simp only [cell,plus,constant,vs.size]
    rw [single vs u (fun _ => n*(d-1)),Nat.mul_comm m n,← Nat.mul_add,
      show d-1+m = d+(m-1) by omega]
  unfold pairsEqual
  rw [commute,scale]
  simp only [row,constant,vs.size]
  ac_rfl

theorem choosePositive (n k : Nat) (h : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero => have : k = 0 := by omega
            rw [this,choose]; decide
  | succ n ih =>
    cases k with
    | zero => rw [choose]; decide
    | succ k =>
      rw [choose]
      exact Nat.lt_of_lt_of_le (ih k (by omega)) (Nat.le_add_left _ _)

/-- Specialization for a uniform random expansion to signed weight-49
    words. The representation hypothesis says equality of polynomial
    outputs agrees with equality of the sampled words. -/
theorem idealExpansion (fs : Space (Table Seeds Output) n)
    (expandMap : Table Seeds Output → Expand)
    (faithful : ∀ g u v, imageOf (expandMap g) u = imageOf (expandMap g) v ↔ g u = g v) :
    total fs.xs (fun g => collisions (expandMap g)) * (2^49 * choose 256 49) =
      n * 256^48 * (2^49 * choose 256 49 + (256^48 - 1)) := by
  have pos : 0 < 2^49 * choose 256 49 :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (choosePositive _ _ (by decide))
  have e (g : Table Seeds Output) : collisions (expandMap g) = pairsEqual seeds g := by
    unfold collisions pairsEqual
    apply eqSum
    intro u
    apply eqSum
    intro v
    by_cases e : g u = g v <;> simp [collide,bit,faithful,e]
  rw [funext e]
  exact idealPairs seeds outputs fs pos

#print axioms count
#print axioms member
#print axioms once
#print axioms idealExpansion

end Ideal

end
end LatticePost.Fork
