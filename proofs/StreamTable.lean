import SeedChecks

/-! Exchange the accepted digits for every polynomial of every seed
    simultaneously. No independence assumption about the observer. -/
namespace LatticePost.Stream
open Lean.Grind PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded
noncomputable section
set_option exponentiation.threshold 42000
attribute [local instance] Semiring.natCast
variable {R I X Y V : Type} {n m l : Nat} [Field R] [LinearOrder R] [OrderedRing R]
variable {b : Space I n}

open Seeded.Codec
variable {w d p q : Nat}

def asList (v : Tuple n w) : Words n w := ⟨List.ofFn v,List.length_ofFn⟩
def asTuple (v : Words n w) : Tuple n w :=
  fun i => v.val[i.val]'(by rw [v.property]; exact i.isLt)

theorem tupleList (x : Tuple n w) : asTuple (asList x) = x := by
  funext i; exact List.getElem_ofFn _

theorem listTuple (v : Words n w) : asList (asTuple v) = v := by
  apply Subtype.ext
  apply List.ext_get
  · exact List.length_ofFn.trans v.property.symm
  · intro i h k; simp only [asList,asTuple,List.get_eq_getElem,List.getElem_ofFn]

def swapDigits (c : Codec w q) (x : Tuple n w) (y : Tuple d q) :=
  let z := c.perm (asList x,asList y)
  (asTuple z.1,asTuple z.2)

theorem twiceDigits (c : Codec w q) (x : Tuple n w) (y : Tuple d q) :
    swapDigits c (swapDigits c x y).1 (swapDigits c x y).2 = (x,y) := by
  have eta {A B : Type} (z : A × B) : (z.1,z.2) = z := rfl
  simp only [swapDigits,listTuple,eta,Codec.involution,tupleList]

def chunks (x : Tuple (256*p) q) (i : Fin p) (j : Fin 256) : Fin q :=
  x ⟨256*i.val + j.val,by omega⟩
def flatten (x : Fin p → Tuple 256 q) (i : Fin (256*p)) : Fin q :=
  x ⟨i.val/256,by omega⟩ ⟨i.val%256,by omega⟩

theorem flatChunks (x : Tuple (256*p) q) : flatten (chunks x) = x := by
  funext i; unfold flatten chunks; congr 1; apply Fin.ext; simp only; omega

theorem chunksFlat (x : Fin p → Tuple 256 q) : chunks (flatten x) = x := by
  funext i j; unfold chunks flatten; congr 1 <;> apply Fin.ext <;> simp only <;> omega

abbrev Batch (p n w : Nat) := Fin p → Tuple n w

def patch (c : Codec w q) (t : Batch p n w) (a : Tuple (256*p) q) : Batch p n w :=
  fun i => (swapDigits c (t i) (chunks a i)).1

def complete (c : Codec w q) (t : Batch p n w) (a : Tuple (256*p) q) : Tuple (256*p) q :=
  flatten fun i => (swapDigits c (t i) (chunks a i)).2

theorem twiceBatch (c : Codec w q) (t : Batch p n w) (a : Tuple (256*p) q) :
    patch c (patch c t a) (complete c t a) = t ∧
    complete c (patch c t a) (complete c t a) = a := by
  constructor
  · funext i; simp only [patch,complete,chunksFlat,twiceDigits]
  · simp only [complete,patch,chunksFlat,twiceDigits,flatChunks]

def flipAll (c : Codec w q) (z : (X → Batch p n w) × (X → Tuple (256*p) q)) :=
  (fun x => patch c (z.1 x) (z.2 x), fun x => complete c (z.1 x) (z.2 x))

theorem twiceAll (c : Codec w q) (z : (X → Batch p n w) × (X → Tuple (256*p) q)) :
    flipAll c (flipAll c z) = z :=
  Prod.ext (funext fun _ => (twiceBatch _ _ _).1) (funext fun _ => (twiceBatch _ _ _).2)

theorem allLaw (c : Codec w q) (raw : Space (X → Batch p n w) m)
    (outputs : Space (X → Tuple (256*p) q) l)
    (test : (X → Batch p n w) → (X → Tuple (256*p) q) → R) :
    (avg raw.xs fun t => avg outputs.xs fun a => test t (fun i => complete c (t i) (a i))) =
    (avg raw.xs fun t => avg outputs.xs fun a => test (fun i => patch c (t i) (a i)) a) := by
  have h := rearrange raw outputs (fun z => test z.1 (flipAll c z).2)
    (flipAll c) (flipAll c) (twiceAll c) (twiceAll c)
  simp only [twiceAll] at h
  exact h.symm

abbrev MatrixTape := Batch 30 341 16777216
abbrev ShortTape := Batch 11 1000 16
abbrev Pads := (Seed → MatrixTape) × (ShortSeed → ShortTape)

def matrixTapes := tab (digits 30) (tuples 341 16777216)
def shortTapes := tab (digits 11) (tuples 1000 16)
def matrixPads := tab seeds32 matrixTapes
def shortPads := tab seeds64 shortTapes
def pads := product matrixPads shortPads

theorem posPads : 0 < pads.xs.length := prodPos _ _ (tabPos _ _) (tabPos _ _)

def routed (t : Pads) (a : PublicTable) (s : Shorts) : Pads :=
  (fun x => patch matrixWord (t.1 x) (a x), fun x => patch shortWord (t.2 x) (s x))

theorem jointLaw (test : Pads → PublicTable → Shorts → R) :
    (avg pads.xs fun t => avg matrices.xs fun a => avg shorts.xs fun s =>
      test t (fun i => complete matrixWord (t.1 i) (a i))
        (fun i => complete shortWord (t.2 i) (s i))) =
    (avg pads.xs fun t => avg matrices.xs fun a => avg shorts.xs fun s =>
      test (routed t a s) a s) := by
  let sw : Pads × (PublicTable × Shorts) → Pads × (PublicTable × Shorts) := fun z =>
    (routed z.1 z.2.1 z.2.2, (fun i => complete matrixWord (z.1.1 i) (z.2.1 i)),
      (fun i => complete shortWord (z.1.2 i) (z.2.2 i)))
  have twice : ∀ z, sw (sw z) = z := by
    intro z
    simp only [sw,routed,(twiceBatch _ _ _).1,(twiceBatch _ _ _).2]
  have h := rearrange pads (product matrices shorts)
    (fun z => test z.1 (sw z).2.1 (sw z).2.2) sw sw twice twice
  simp only [twice,productMean] at h
  exact h.symm

#print axioms twiceBatch
#print axioms allLaw
#print axioms jointLaw
end
end LatticePost.Stream
