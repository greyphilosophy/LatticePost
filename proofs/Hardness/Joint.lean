import Hardness.Transcript
/-! Keep the verification bit together with just one named oracle event.
    For this route family these joint counts determine the entire verification
    rule on eligible packets. This identifies the boundary of the countermodel. -/
namespace LatticePost.Barrier
open PointMass Classical Hidden ClassicalGame Transform Adaptive
open ClassicalStep Bounds QuantumForgery Wide.ForgeryGame Seeded Stream Wire
noncomputable section
set_option exponentiation.threshold 66000
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

def joint (P : Oracle → Prop) (x : Input) (v : Seeds) :=
  ClassicalGame.weighted tables.xs (fun h => indicator (v = h x)) (fun h => indicator (P h))

theorem jointLaw (x y : Input) (v : Seeds) :
    2^384 * joint (fun h => v = h y) x v =
      if x = y then tables.xs.length else count (fun h => v = h x) := by
  by_cases eq : x = y
  · subst y
    have sq (P : Prop) : indicator P * indicator P = indicator P := by
      unfold indicator; split <;> simp
    simp only [joint,ClassicalGame.weighted,sq,lookupCount,if_true]
  · rw [if_neg eq]
    exact freshCount [x] (fun h => indicator (v = h x))
      (by intro h g agree; simp only [agree x (by simp)]) y (by simp [Ne.symm eq]) v

theorem determines (x y : Input) (v : Seeds) :
    2^384 * joint (fun h => v = h y) x v = tables.xs.length ↔ x = y := by
  rw [jointLaw]
  split
  · exact iff_of_true rfl (by assumption)
  · rename_i ne
    have z : 2^384 * count (fun h => v = h x) = tables.xs.length := lookupCount x v
    have p := oracleCount
    exact iff_of_false (by omega) ne

def SameJoint (C E : Check) := ∀ past tag xs x v,
  joint (C past tag xs) x v = joint (E past tag xs) x v

theorem identified (X Y : Route) (d : DigestMap) (past : List Payload)
    (tag : Byte) (xs : List Byte) (p : Payload) (s : Signature)
    (decoded : submission tag xs = some (p,s)) (fr : p ∉ past)
    (eq : SameJoint (accepts X d) (accepts Y d)) :
    X (message d p) s = Y (message d p) s := by
  let x := X (message d p) s
  have test := eq past tag xs x s.1
  unfold accepts at test
  simp only [decoded,fr,not_false_eq_true,true_and] at test
  apply (determines x _ s.1).mp
  rw [← test]
  exact (determines x x s.1).mpr rfl

theorem jointIff (X Y : Route) (d : DigestMap) :
    SameJoint (accepts X d) (accepts Y d) ↔ accepts X d = accepts Y d := by
  constructor
  · intro eq
    funext past tag xs h
    unfold accepts
    cases hs : submission tag xs with
    | none => rfl
    | some pair =>
      obtain ⟨p,s⟩ := pair
      by_cases fr : p ∉ past
      · simp only [identified X Y d past tag xs p s hs fr eq]
      · simp [fr]
  · intro eq
    rw [eq]
    intro _ _ _ _ _; rfl

#print axioms jointLaw
#print axioms determines
#print axioms identified
#print axioms jointIff
end
end LatticePost.Barrier
