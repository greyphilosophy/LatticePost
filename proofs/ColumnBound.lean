import OddChallenge
import QuantumTarget

/-! An input-information lower bound for the actual seed target. -/
namespace LatticePost.ColumnInformation
open Classical PointMass ClassicalGame Transform Bounds Ordinary QuantumTarget
noncomputable section
set_option exponentiation.threshold 42000

def bins (t : Relation) : Tuple 1536 49 := fun i => ⟨(t i).val / 171029,by omega⟩

theorem unique (a : Matrix) (f : Expand) (o : Offer) (v : Seeds) (t u : Relation)
    (ht : accepts a t f o v) (hu : accepts a u f o v) (same : bins t = bins u) :
    t = u := by
  have eq : Recovery.full t = Recovery.full u := by
    funext r
    let diff : Signed := fun j => 1*Recovery.full t r j + (-1)*Recovery.full u r j
    have small : Forgery.Bounded diff 171028 := by
      intro i
      have e := congrArg Fin.val (congrFun same (output r i))
      unfold diff Recovery.full
      simp only [bins] at e
      omega
    have zero (i : Index) : action diff o.vector.c.val i = 0 := by
      have bd := Forgery.actionBound _ _ small o.vector.c i
      have e := (ht.2.2.2.2 r i).trans (hu.2.2.2.2 r i).symm
      have lin := actionLin (Recovery.full t r) (Recovery.full u r) 1 (-1) o.vector.c.val i
      unfold diff at bd ⊢
      omega
    funext i
    have h := integral o.vector.c 171028 diff zero small i
    unfold diff at h
    omega
  exact (Recovery.flatFull t).symm.trans
    ((congrArg _ eq).trans (Recovery.flatFull u))

theorem count (a : Matrix) (f : Expand) (h : Oracle) {d : Nat}
    (msg : Relation → Fin d) (answer : Fin d → Offer) :
    total columns.xs (fun t => let o := answer (msg t)
      bit (accepts a t f o (h o.vector.input))) ≤ d * 49^1536 := by
  refine projection _ columns.once _ ?_ (product (digits d) (tuples 1536 49))
    (fun t => (msg t,bins t)) ?_
  · intro t; dsimp only; unfold bit; split <;> omega
  · intro t u ht hu same
    have e : msg u = msg t := (congrArg Prod.fst same).symm
    rw [e] at hu
    exact unique a f (answer (msg t)) _ t u
      (by simpa [bit] using ht) (by simpa [bit] using hu) (congrArg Prod.snd same)

theorem thresholds :
    32 * (2^26699 * 49^1536) < 7 * columns.xs.length ∧
    2^129 * (2^26572 * 49^1536) < columns.xs.length := by
  rw [columns.size]; decide +kernel

#print axioms unique
#print axioms count
#print axioms thresholds
end
end LatticePost.ColumnInformation
