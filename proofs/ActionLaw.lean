import SignedWords
import CompletionCells

/-! A coefficient of the actual negacyclic product has the signed
    word law. Each input digit is resampled by an involution, leaving
    all other coordinates of the low column fixed. -/
namespace LatticePost.Completion
open PointMass
open Transform (Index)
open ClassicalGame (Signed Term roll turn action prodSum reindex)
open scoped Lean.Grind
set_option maxHeartbeats 900000
variable {N b : Nat}

def replace (x : Tuple N b) (j : Fin N) (v : Fin b) : Tuple N b :=
  fun k => if k = j then v else x k

def swapAt (j : Fin N) (p : Tuple N b × Fin b) :=
  (replace p.1 j p.2,p.1 j)

theorem swapAtTwice (j : Fin N) (p : Tuple N b × Fin b) :
    swapAt j (swapAt j p) = p := by
  apply Prod.ext
  · funext k
    by_cases h : k = j <;> simp [swapAt,replace,h]
  · simp [swapAt,replace]

theorem fresh (j : Fin N) (f : Tuple N b → Nat) :
    b*total (tuples N b).xs f =
    total (tuples N b).xs (fun x => total (digits b).xs (fun v => f (replace x j v))) := by
  have e := reindex (product (tuples N b) (digits b)) (swapAt j) (swapAt j)
    (swapAtTwice j) (swapAtTwice j) (fun p => f p.1)
  rw [prodSum,prodSum] at e
  simp only [constant,(digits b).size] at e
  rw [ClassicalGame.scaleL]
  exact e.symm

theorem sumNatDigits (b : Nat) (f : Nat → Nat) :
    (↑(total (digits b).xs (fun i => f i.val)) : Int) =
      sumN (fun i => (f i : Int)) b := by
  change (↑(total (List.ofFn (n := b) id) (fun i => f i.val)) : Int) = _
  induction b with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ_last,sumAppend,Int.natCast_add]
    have e : List.ofFn (fun i : Fin n => id i.castSucc) =
        (List.ofFn (n := n) id).map Fin.castSucc := by
      apply List.ext_getElem
      · simp
      · intro i hi h
        simp
    rw [e,sumMap,sumN,← ih]
    simp [total]

def posAt (j : Index) (k : Nat) : Index := ⟨(j.val+256-k)%256,by omega⟩

theorem posUnique (j a b : Index) (eq : posAt j a.val = posAt j b.val) : a = b := by
  have h := congrArg Fin.val eq
  dsimp only [posAt] at h
  apply Fin.ext
  omega

theorem rollAt (x : Signed) (j : Index) (k : Nat) (lt : k < 256) :
    roll x k j = if j.val < k then -x (posAt j k) else x (posAt j k) := by
  induction k generalizing j with
  | zero =>
    have h : posAt j 0 = j := by apply Fin.ext; dsimp only [posAt]; omega
    rw [roll,h,if_neg (by omega)]
  | succ k ih =>
    cases j using Fin.cases with
    | zero =>
      have e : posAt (Fin.last 255) k = posAt 0 (k+1) := by
        apply Fin.ext
        dsimp only [posAt,Fin.val_last,Fin.val_zero]
        omega
      change -roll x k (Fin.last 255) = _
      rw [ih _ (by omega),if_neg (by simp; omega),if_pos (by simp),e]
    | succ i =>
      have e : posAt i.castSucc k = posAt i.succ (k+1) := by
        apply Fin.ext
        simp only [posAt,show i.castSucc.val = i.val by rfl,Fin.val_succ]
        omega
      change roll x k i.castSucc = _
      rw [ih _ (by omega),e]
      simp

def negative (j : Index) (e : Term) := xor e.2 (decide (j.val < e.1.val))
def shiftOne (neg : Bool) (v : Int) := if neg then -v else v

theorem actionCons (x : Signed) (j : Index) (e : Term) (ts : List Term) :
    action x (e::ts) j =
      action x ts j + shiftOne (negative j e) (x (posAt j e.1.val)) := by
  simp only [action,rollAt _ _ _ e.1.isLt]
  cases b' : e.2 <;> by_cases h : j.val < e.1.val <;>
    simp [negative,shiftOne,b',h] <;> omega

def lowPoly (idx : Index → Fin N) (x : Tuple N 8192) : Signed :=
  fun i => (x (idx i)).val - (4095 : Int)

theorem actionRest (idx : Index → Fin N) (inj : ∀ a b, idx a = idx b → a = b)
    (x : Tuple N 8192) (v : Fin 8192) (j a : Index) (ts : List Term)
    (miss : a ∉ ts.map Prod.fst) :
    action (lowPoly idx (replace x (idx (posAt j a.val)) v)) ts j =
    action (lowPoly idx x) ts j := by
  induction ts with
  | nil => simp only [action]
  | cons e ts ih =>
    have ne : idx (posAt j e.1.val) ≠ idx (posAt j a.val) := by
      intro eq
      exact miss (List.mem_cons.mpr (Or.inl (posUnique j e.1 a (inj (posAt j e.1.val) (posAt j a.val) eq)).symm))
    rw [actionCons _ j e ts,actionCons (lowPoly idx x) j e ts,ih (fun h => miss (List.mem_cons_of_mem _ h))]
    have same : lowPoly idx (replace x (idx (posAt j a.val)) v) (posAt j e.1.val) = lowPoly idx x (posAt j e.1.val) := by
      simp only [lowPoly,replace,if_neg ne]
    rw [same]

def contribution (neg : Bool) (i : Nat) := if neg then 4095-(i : Int) else (i : Int)-4095

theorem freshAction (idx : Index → Fin N) (inj : ∀ a b, idx a = idx b → a = b)
    (j : Index) (e : Term) (ts : List Term) (miss : e.1 ∉ ts.map Prod.fst)
    (f : Int → Nat) :
    8192*total (tuples N 8192).xs (fun x => f (action (lowPoly idx x) (e::ts) j)) =
    total (tuples N 8192).xs (fun x => total (digits 8192).xs (fun v =>
      f (action (lowPoly idx x) ts j + contribution (negative j e) v.val))) := by
  rw [fresh (idx (posAt j e.1.val))]
  apply congrArg (total _)
  funext x
  apply congrArg (total _)
  funext v
  rw [actionCons,actionRest idx inj x v j e.1 ts miss]
  apply congrArg f
  apply congrArg (_ + ·)
  simp only [lowPoly,replace,if_true,shiftOne,contribution]
  split <;> omega

theorem actionLaw (idx : Index → Fin N) (inj : ∀ a b, idx a = idx b → a = b)
    (j : Index) (ts : List Term) (nd : (ts.map Prod.fst).Nodup) (f : Int → Nat) :
    (8192 : Int)^ts.length *
      ↑(total (tuples N 8192).xs (fun x => f (action (lowPoly idx x) ts j))) =
    8192^N * signed (ts.map (negative j)) (fun z => (f z : Int)) := by
  induction ts generalizing f with
  | nil =>
    simp only [action,List.length_nil,List.map_nil,constant,(tuples N 8192).size,
      Int.natCast_mul,Int.natCast_pow,signed,signedN]
    rw [show (8192:Int)^0 = 1 by rfl,Int.one_mul]
    rfl
  | cons e ts ih =>
    obtain ⟨miss,rest⟩ := List.nodup_cons.mp nd
    let g := fun z => total (digits 8192).xs (fun v =>
      f (z + contribution (negative j e) v.val))
    have h := freshAction idx inj j e ts miss f
    have eq (z : Int) : (g z : Int) =
        sumN (fun i => (f (z + contribution (negative j e) i) : Int)) 8192 :=
      sumNatDigits 8192 (fun i => f (z + contribution (negative j e) i))
    rw [List.length_cons,Int.pow_succ,Int.mul_assoc,
      show (8192 : Int) = ↑(8192 : Nat) by rfl,← Int.natCast_mul,h]
    have hh := ih rest g
    simp only [eq] at hh
    rw [List.map_cons,signed,signedN]
    exact hh

#print axioms fresh
#print axioms rollAt
#print axioms actionLaw
end LatticePost.Completion
