import ActionSpread

/-! Actual adjusted coefficients for both layouts, with a fixed valid
    challenge and fixed upper labels for the low-column cells. -/
namespace LatticePost.Completion.Variance
open PointMass Fork.Ideal
open Transform (Index)
set_option exponentiation.threshold 90000
set_option maxHeartbeats 1300000

def absTotal {N : Nat} (v : Tuple N 8192 → Fin N → Int) (x : Tuple N 8192) :=
  sumZ (letters N) (fun i => magnitude (v x i))

def idx44 (i : Fin 1024) := Sign44.output ⟨i.val/256,by omega⟩

theorem variance44 (a : Tuple 1024 1023) (c : Sign44.Challenge)
    (nd : (c.val.map Prod.fst).Nodup) :
    let xs := points 1024 8192
    spread xs (absTotal (fun x => Sign44.adjust (column44 a x) c)) ≤
      xs.length * xs.length * ((39 : Int)*1024*79359344) := by
  have layout : stride idx44 := by intro i j; rfl
  have len : c.val.length = 39 := c.property
  have h := overall idx44 layout c.val nd (by omega) 11779 79359344
    (by rw [len]; decide) (by rw [len]; exact lower44)
  rw [len] at h
  have eq : absTotal (fun x => Sign44.adjust (column44 a x) c) =
      aggregate (letters 1024) (absolute idx44 c.val) := by
    funext x
    simp only [absTotal,Sign44.adjust,Sign44.flatten,low44]
    rfl
  rw [eq]
  exact h

#print axioms variance44

def idx65 (i : Fin 1536) := Transform.output ⟨i.val/256,by omega⟩

theorem variance65 (a : Tuple 1536 1023) (c : ClassicalGame.Challenge)
    (nd : (c.val.map Prod.fst).Nodup) :
    let xs := points 1536 8192
    spread xs (absTotal (fun x => ClassicalGame.adjust (column65 a x) c)) ≤
      xs.length * xs.length * ((49 : Int)*1536*99867649) := by
  have layout : stride idx65 := by intro i j; rfl
  have len : c.val.length = 49 := c.property
  have h := overall idx65 layout c.val nd (by omega) 13197 99867649
    (by rw [len]; decide) (by rw [len]; exact lower65)
  rw [len] at h
  have eq : absTotal (fun x => ClassicalGame.adjust (column65 a x) c) =
      aggregate (letters 1536) (absolute idx65 c.val) := by
    funext x
    simp only [absTotal,ClassicalGame.adjust,ClassicalGame.flatten,low65]
    rfl
  rw [eq]
  exact h

#print axioms variance65

end LatticePost.Completion.Variance
