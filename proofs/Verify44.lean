import Wire44
import Bounded44
import OddChallenge

/-! A separate public verifier for the 44 model. The trusted input matrix
    is already expanded. The verification equation uses only t₁ and z. -/
namespace LatticePost.Sign44
open PointMass
open Transform (Index)
open ClassicalGame (action)
open Stream (Byte)
open Seeded (Bytes)
noncomputable section
set_option exponentiation.threshold 42000

abbrev Public := Tuple 1024 1024
def canonical (t : Full) := ∀ r j, 0 ≤ t r j ∧ t r j < 8380417

theorem honestRange (a : Matrix) (sk : Secrets) : canonical (relation a sk) := by
  intro r j; unfold relation; omega

def compress (t : Full) : Public :=
  fun i => Fin.ofNat 1024 ((flatten t i + 4095) / 8192).toNat

def upper (pub : Public) : Full := fun r i => 8192 * (pub (output r i)).val

theorem splitColumn (t : Full) (ok : canonical t) (r : Row) (i : Index) :
    upper (compress t) r i + t0 t r i = t r i := by
  have ei : (output r i).val / 256 = r.val := by simp only [output]; omega
  have ej : (output r i).val % 256 = i.val := by simp only [output]; omega
  have pos : flatten t (output r i) = t r i :=
    by unfold flatten; rw [show (⟨(output r i).val / 256,by omega⟩ : Row) = r from Fin.ext ei, show (⟨(output r i).val % 256,by omega⟩ : Index) = i from Fin.ext ej]
  have := ok r i
  unfold upper compress
  rw [pos]
  simp only [Fin.ofNat,t0]
  omega

def corrected (v : Image) (h : Hint) : Digits :=
  fun i => ⟨(useHint (h i) (v i)).toNat, by unfold useHint high; split <;> first | omega | split <;> omega⟩

def publicPoint (a : Matrix) (pub : Public) (c : Challenge) (s : Signature) : Digits :=
  corrected (flatten (residual a (upper pub) s.2.1 c)) s.2.2

private theorem congruent (a : Matrix) (t : Full) (ok : canonical t)
    (z : Vector) (c : Challenge) (r : Row) (i : Index) :
    residual a (upper (compress t)) z c r i =
      (residual a t z c r i + center (action (t0 t r) c.val i)) % 8380417 := by
  have split : (fun j => 1 * upper (compress t) r j + 1 * t0 t r j) = t r := by
    funext j
    rw [Int.one_mul,Int.one_mul,splitColumn t ok]
  have eq := ColumnInformation.actionLin (upper (compress t) r) (t0 t r) 1 1 c.val i
  rw [split] at eq
  unfold residual center
  omega

theorem align (a : Matrix) (t : Full) (ok : canonical t) (z : Vector)
    (c : Challenge) (u : Image) (seed : Seeds)
    (res : u = flatten (residual a t z c))
    (small : ∀ j, -95232 < adjust t c j ∧ adjust t c j < 95232) :
    publicPoint a (compress t) c (seed,z,hint u (adjust t c)) = encode u := by
  funext j
  apply Fin.ext
  apply congrArg Int.toNat
  let v := adjust t c j
  have sm : -95232 < v ∧ v < 95232 := small j
  have eq : flatten (residual a (upper (compress t)) z c) j = (u j + v) % 8380417 := by
    rw [res]
    exact congruent a t ok z c _ _
  change useHint (decide (high (u j + v) ≠ high (u j)))
    (flatten (residual a (upper (compress t)) z c) j) = high (u j)
  have hc := hintCorrect (u j + v) (-v) (by omega)
  rw [show u j + v + -v = u j by omega] at hc
  rw [eq]
  simpa only [useHint,lowPart,high,Int.emod_emod] using hc

theorem postPoint (a : Matrix) (t : Full) (ht : canonical t) (f : Expand) (mu : Digest)
    (v : Seeds) (z : Vector) (x : Input) (s : Signature)
    (ok : post a t f mu v z = some (x,s)) :
    s.1 = v ∧ (mu,publicPoint a (compress t) (f v) s) = x ∧ allowed s := by
  simp only [post,bindPoint,after] at ok
  split at ok
  · rename_i passed
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
    rw [← ok.1,← ok.2]
    exact ⟨rfl,congrArg (fun b => (mu,b)) (align a t ht z (f v) _ v rfl passed.1.2.1),
      passed.2,passed.1.2.2⟩
  · cases ok

theorem honestPoint (a : Matrix) (sk : Secrets) (f : Expand) (lo : Vector)
    {w : Nat} (x : Mask (w+156)) (v : Seeds) (s : Signature)
    (ok : check a sk f lo x v = some s) :
    s.1 = v ∧ publicPoint a (compress (relation a sk)) (f v) s =
      encode (image a (draw lo x)) := by
  let y := maskAt lo x
  let u := flatten (residual a sk.s2 y (f v))
  have res := congrArg flatten (residualEq a sk y (f v))
  simp only [check,after] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i passed
  cases ok
  exact ⟨rfl,(align a _ (honestRange a sk) _ (f v) u v res passed.1.2.1).trans
    (programPoint a sk y (f v) passed.1.1).symm⟩

#print axioms splitColumn
#print axioms postPoint
#print axioms honestPoint
end
end LatticePost.Sign44
