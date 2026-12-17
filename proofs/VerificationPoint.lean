import OddChallenge
import WideChecks

/-! The public verification point reconstructs the commitment recorded on
    acceptance. The same correction applies to honest and simulated replies. -/
namespace LatticePost.Audit
open ClassicalGame PointMass Transform Bounds Wide.ForgeryGame

private theorem sameHint (h : Bool) (x y : Int)
    (eq : x % 8380417 = y % 8380417) : useHint h x = useHint h y := by
  simp only [useHint,lowPart,high,eq]

private theorem highWithCorrection (r v x : Int)
    (eq : x % 8380417 = (r+v) % 8380417)
    (small : -261888 < v ∧ v < 261888) :
    useHint (decide (high (r+v) ≠ high r)) x = high r := by
  rw [sameHint _ _ _ eq]
  have h := hintCorrect (r+v) (-v) (by omega)
  rw [show r+v + -v = r by omega] at h
  exact h

private theorem congruent (a : Matrix) (t : Full) (z : ClassicalGame.Vector)
    (c : Challenge) (r : Row) (i : Index) :
    (mat a z r i - action (Forgery.rounded t r) c.val i) % 8380417 =
      (residual a t z c r i + center (action (t0 t r) c.val i)) % 8380417 := by
  have split : (fun j => 1 * Forgery.rounded t r j + 1 * t0 t r j) = t r := by
    funext j
    unfold Forgery.rounded t0
    omega
  have h := ColumnInformation.actionLin (Forgery.rounded t r) (t0 t r) 1 1 c.val i
  rw [split] at h
  unfold residual center
  omega

theorem align (a : Matrix) (col : Relation) (z : ClassicalGame.Vector)
    (c : Challenge) (u : Image)
    (res : u = flatten (residual a (Recovery.full col) z c))
    (small : ∀ j, -261888 < adjust (Recovery.full col) c j ∧
      adjust (Recovery.full col) c j < 261888) :
    Forgery.highDigits (Forgery.verification a col z c)
      (hint u (adjust (Recovery.full col) c)) = ClassicalGame.encode u := by
  funext j
  let r : Row := ⟨j.val / 256,by omega⟩
  let i : Index := ⟨j.val % 256,by omega⟩
  have idx : j = output r i := Fin.ext (Nat.div_add_mod _ _).symm
  have h : Forgery.verification a col z c r i % 8380417 =
      (u (output r i) + adjust (Recovery.full col) c (output r i)) % 8380417 := by
    rw [← idx,res]
    exact congruent a (Recovery.full col) z c r i
  have digit := Forgery.readDigit (Forgery.verification a col z c)
    (hint u (adjust (Recovery.full col) c)) r i
  rw [hint,highWithCorrection _ _ _ h (small _)] at digit
  apply Fin.ext
  rw [idx]
  exact congrArg Int.toNat digit |>.trans rfl


theorem simulatedPoint (a : Matrix) (t : Relation) (f : Expand) (mu : Digest)
    (v : Seeds) (z : ClassicalGame.Vector) (x : Input) (s : Signature)
    (ok : post a (Recovery.full t) f mu v z = some (x,s)) :
    Ordinary.checkPoint a (Ordinary.compress t) f mu s = x := by
  simp only [post,bindPoint,after] at ok
  split at ok
  · rename_i passed
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
    rw [← ok.1,← ok.2,← Ordinary.pointEq]
    exact congrArg (fun ds => (mu,ds)) (align a t z (f v) _ rfl passed.2.1)
  · cases ok

#print axioms align
#print axioms simulatedPoint
end LatticePost.Audit
