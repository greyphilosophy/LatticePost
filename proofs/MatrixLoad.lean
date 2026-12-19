import MatrixRead

/-! Entry order and the early stop at the 256th accepted coefficient.
    Both modes hash the column byte before the row byte. -/
namespace LatticePost.Reference.Setup
open PointMass (Tuple Matrix)
open Stream Seeded
noncomputable section

def consume : Nat → List Triple → Option (List Transform.F)
  | 0,_ => some []
  | _+1,[] => none
  | k+1,x::xs =>
    match matrixWord.read x with
    | none => consume (k+1) xs
    | some a => (consume k xs).map (a :: ·)

theorem takeFirst (k : Nat) (xs : List Triple) :
    consume k xs =
      let ys := xs.filterMap matrixWord.read
      if k ≤ ys.length then some (ys.take k) else none := by
  induction xs generalizing k with
  | nil => cases k <;> simp [consume]
  | cons x xs ih =>
    cases k with
    | zero => simp [consume]
    | succ k =>
      rw [consume,List.filterMap_cons]
      cases matrixWord.read x <;> simp only [ih,List.length_cons,Nat.succ_le_succ_iff,
        List.take_succ_cons]
      split <;> rfl

def address (rho : Seed) (col row : Nat) :=
  (true,List.ofFn rho ++ [Fin.ofNat 256 col,Fin.ofNat 256 row])

def words (src : Wire.Source) (rho : Seed) (col row : Nat) : PolyWords :=
  triples (Stream.first 1024 (src (address rho col row)))

def table (p cols : Nat) (src : Wire.Source) (rho : Seed) : Batch p 341 16777216 :=
  fun i => words src rho (i.val%cols) (i.val/cols)

def matrix (p cols : Nat) (src : Wire.Source) (rho : Seed) :=
  load matrixWord (table p cols src rho) (fun _ => 0)

theorem readEntry {p cols : Nat} (src : Wire.Source) (rho : Seed)
    (a : Tuple (256*p) 8380417) (ok : matrix p cols src rho = some a) (i : Fin p) :
    consume 256 (List.ofFn (words src rho (i.val%cols) (i.val/cols))) =
      some (List.ofFn (chunks a i)) := by
  have h := (loaded _ _ _ _).mp ok
  rw [takeFirst,h.2 i]
  have e := h.1 i
  simp only [enough,table,asList] at e
  simp only [table,asList,if_pos e]

theorem address65 (rho : Seed) (i : Fin 30) :
    address rho (i.val%5) (i.val/5) = Wire.render (.matrix rho i) := by
  simp only [address,Wire.render,Wire.matrixBytes,Fin.ofNat,
    Nat.mod_eq_of_lt (by omega : i.val%5 < 256),Nat.mod_eq_of_lt (by omega : i.val/5 < 256)]

theorem entry44 (src : Wire.Source) (rho : Seed) (a : Sign44.Matrix)
    (ok : matrix 16 4 src rho = some a) (r : Sign44.Row) (c : Sign44.Column) :
    consume 256 (List.ofFn (words src rho c.val r.val)) =
      some (List.ofFn fun j => a (Sign44.entry r c j)) := by
  have h := readEntry src rho _ ok ⟨4*r.val+c.val,by omega⟩
  simp only [show (4*r.val+c.val)%4 = c.val by omega,
    show (4*r.val+c.val)/4 = r.val by omega] at h
  rw [h]
  congr 2
  funext j
  apply congrArg a
  exact Fin.ext (by simp only [Sign44.entry]; omega)

theorem entry65 (src : Wire.Source) (rho : Seed) (a : Matrix)
    (ok : matrix 30 5 src rho = some a) (r : Transform.Row) (c : Transform.Column) :
    consume 256 (List.ofFn (words src rho c.val r.val)) =
      some (List.ofFn fun j => a (Transform.entry r c j)) := by
  have h := readEntry src rho _ ok ⟨5*r.val+c.val,by omega⟩
  simp only [show (5*r.val+c.val)%5 = c.val by omega,
    show (5*r.val+c.val)/5 = r.val by omega] at h
  rw [h]
  congr 2
  funext j
  apply congrArg a
  exact Fin.ext (by simp only [Transform.entry]; omega)

#print axioms takeFirst
#print axioms entry44
#print axioms entry65
end
end LatticePost.Reference.Setup
