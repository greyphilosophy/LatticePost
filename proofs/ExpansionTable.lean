/-! Finite counts of unfinished challenge draws. A row is indexed by
    the number of coefficients still required, starting at one. -/
namespace LatticePost.Reference.Expansion

def step : List Nat → Nat → Nat → List Nat
  | [],_,_ => []
  | a :: tail,k,prev => (k*a + (256-k)*prev) :: step tail (k+1) a

def table (limit : Nat) : Nat → List Nat
  | 0 => List.replicate limit 1
  | n+1 => step (table limit n) 0 0

def count (n need : Nat) := (table need n).getLast?.getD 0

def walk : Nat → Nat → Nat
  | _,0 => 0
  | 0,_+1 => 1
  | n+1,k+1 => k*walk n (k+1) + (256-k)*walk n k

def row (n k : Nat) : Nat → List Nat
  | 0 => []
  | d+1 => walk n (k+1) :: row n (k+1) d

theorem rowBase (k d : Nat) : row 0 k d = List.replicate d 1 := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => rw [row,walk,ih,List.replicate_succ]

theorem rowStep (n k d : Nat) :
    step (row n k d) k (walk n k) = row (n+1) k d := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => rw [row,step,ih,row,walk]

theorem tableEq (limit n : Nat) : table limit n = row n 0 limit := by
  induction n with
  | zero => rw [table,rowBase]
  | succ n ih =>
    rw [table,ih]
    simpa only [walk] using rowStep n 0 limit

theorem lastRow (n k d : Nat) : (row n k (d+1)).getLast? = some (walk n (k+d+1)) := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    rw [row]
    rw [List.getLast?_cons,ih,show k+1+d+1 = k+(d+1)+1 by omega]
    rfl

theorem countEq (n need : Nat) : count n need = walk n need := by
  rw [count,tableEq]
  cases need with
  | zero => rw [walk]; rfl
  | succ k => rw [lastRow,Nat.zero_add]; rfl

#print axioms countEq

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 10000

theorem interval44 : (256^248 : Nat) < count 248 39 * 2^532 ∧
    count 248 39 * 2^531 ≤ 256^248 := by decide +kernel

theorem interval65 : (256^248 : Nat) < count 248 49 * 2^426 ∧
    count 248 49 * 2^425 ≤ 256^248 := by decide +kernel

#print axioms interval44
#print axioms interval65
end LatticePost.Reference.Expansion
