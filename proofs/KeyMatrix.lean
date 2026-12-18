import KeyCompare
import MatrixLoad

/-! Only complete triples are considered. Stop immediately after 256
    accepted entries. The XOF address is public and column comes first. -/
namespace LatticePost.Reference.CSource.Expansion
open Transform (F Poly)
open Seeded (Bytes Seed matrixWord)
open Stream (Byte enough asList chunks flatten)
open PointMass (Tuple)
open Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def candidate (b : Bytes 1024) (k : Fin 341) : Option F :=
  let x := triple (b ⟨3*k.val,by omega⟩).val (b ⟨3*k.val+1,by omega⟩).val
    (b ⟨3*k.val+2,by omega⟩).val
  if take x then some (Fin.ofNat 8380417 x) else none

theorem candidateEq (b : Bytes 1024) (k : Fin 341) :
    candidate b k = matrixWord.read (Setup.triples b k) := by
  rw [Setup.triples,Setup.readTriple]
  unfold candidate take
  dsimp only
  simp only [decide_eq_true_eq,triple,InputWords.matrix,InputWords.join3]
  split <;> rename_i h
  · exact congrArg some (Fin.ext (Nat.mod_eq_of_lt h))
  · rfl

def scan (b : Bytes 1024) : Nat → List (Fin 341) → Option (List F)
  | 0, _ => some []
  | _+1, [] => none
  | n+1, i::is =>
    match candidate b i with
    | none => scan b (n+1) is
    | some a => (scan b n is).map (a :: ·)

theorem scanEq (b : Bytes 1024) (n : Nat) (is : List (Fin 341)) :
    scan b n is = Setup.consume n (is.map (Setup.triples b)) := by
  induction is generalizing n with
  | nil => cases n <;> rfl
  | cons i is ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [scan,List.map_cons,Setup.consume,candidateEq,ih]; rfl

def entry (b : Bytes 1024) : Option Poly :=
  (scan b 256 (List.ofFn id)).map fun xs j => xs[j.val]?.getD 0

private theorem mapped {n : Nat} {α : Type} (f : Fin n → α) :
    (List.ofFn id).map f = List.ofFn f := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem entryEq (b : Bytes 1024) (pad : Poly) :
    entry b =
      if enough matrixWord 256 (Setup.triples b) then
        some (Stream.swapDigits matrixWord (Setup.triples b) pad).2 else none := by
  rw [entry,scanEq,mapped,Setup.takeFirst]
  by_cases good : enough matrixWord 256 (Setup.triples b)
  · rw [if_pos good]
    dsimp only
    have h := Stream.collected matrixWord (Setup.triples b) pad good
    unfold asList at h
    unfold enough asList at good
    rw [if_pos good,← h,Option.map_some]
    apply congrArg some
    funext j
    simp only [List.getElem?_ofFn,dif_pos j.isLt,Option.getD_some]
  · rw [if_neg good]
    unfold enough asList at good
    dsimp only
    rw [if_neg good]
    rfl

def request (src : Wire.Source) (rho : Seed) (col row : Nat) :=
  Stream.first 1024 (src (true,List.ofFn rho ++ [Fin.ofNat 256 col,Fin.ofNat 256 row]))

def expand (p cols : Nat) (src : Wire.Source) (rho : Seed) : Option (Tuple (256*p) 8380417) :=
  let entries := fun i : Fin p => entry (request src rho (i.val%cols) (i.val/cols))
  if (List.ofFn entries).all Option.isSome then
    some (flatten fun i => (entries i).getD (fun _ => 0))
  else none

theorem expandEq (p cols : Nat) (src : Wire.Source) (rho : Seed) :
    expand p cols src rho = Setup.matrix p cols src rho := by
  let data := Setup.table p cols src rho
  let entries := fun i : Fin p => entry (request src rho (i.val%cols) (i.val/cols))
  let pad : Tuple (256*p) 8380417 := fun _ => 0
  have each (i : Fin p) : entries i =
      if enough matrixWord 256 (data i) then
        some (Stream.swapDigits matrixWord (data i) (chunks pad i)).2 else none :=
    entryEq _ _
  have full : (List.ofFn entries).all Option.isSome = true ↔ Setup.full matrixWord data := by
    rw [List.all_eq_true,allOfFn,Setup.full]
    apply forall_congr'
    intro i
    rw [each]
    split <;> rename_i h <;> simp [h]
  unfold expand Setup.matrix Setup.load
  dsimp only
  by_cases h : Setup.full matrixWord data
  · rw [if_pos (full.mpr h),if_pos h]
    apply congrArg some
    apply congrArg flatten
    funext i
    change (entries i).getD _ = _
    rw [each i,if_pos (h i)]
    rfl
  · rw [if_neg (mt full.mp h),if_neg h]

#print axioms candidateEq
#print axioms expandEq
end LatticePost.Reference.CSource.Expansion
