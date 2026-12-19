import SignedWords

/-! Lower bounds on the mean absolute signed sum for all sign patterns.
    Pair a sum with its reflection and retain both shortfall terms. -/
namespace LatticePost.Completion
set_option maxHeartbeats 950000
set_option exponentiation.threshold 80000
set_option maxRecDepth 8000

theorem lowerPair (t d : Nat) (lo : 4095*t ≤ d) (hi : d ≤ 4096*t) (s : Int) :
    (shortfall t s + shortfall t s) +
      (shortfall t (8191*t-s) + shortfall t (8191*t-s)) ≤
    magnitude (s-d) + magnitude (8191*t-s-d) := by
  unfold magnitude shortfall
  omega

theorem lowerMoment (bs : List Bool) (pos : 0 < bs.length) :
    2*boxes bs.length (bs.length+1) (4095*bs.length-1) ≤ signed bs magnitude := by
  let t := bs.length
  let f : Int → Int := fun s => magnitude (s-shift bs)
  let g := shortfall t
  have h := cubeLE (b := 8192) t
    (fun s => (g s+g s)+(g (8191*t-s)+g (8191*t-s)))
    (fun s => f s + f (8191*t-s))
    (fun s _ => lowerPair t _ (shiftBounds bs).1 (shiftBounds bs).2 s)
  rw [cubeAdd,cubeAdd,cubeAdd,cubeAdd] at h
  have sym := cubeReverse t f
  have sym' := cubeReverse t g
  unfold cube at sym sym'
  rw [← sym,← sym'] at h
  have m : cubeN 8192 t (fun s => g s) = _ := shortfallEq t pos
  rw [m] at h
  have e : signed bs magnitude = cubeN 8192 t (fun s => f s) := signedEq bs _
  rw [e]
  change 2*boxes t (t+1) (4095*t-1) ≤ _
  omega

theorem lower44 (bs : List Bool) (len : bs.length = 39) :
    11779*(8192:Int)^39 ≤ signed bs magnitude := by
  refine Int.le_trans ?_ (lowerMoment bs (by omega))
  rw [len]
  decide +kernel

theorem lower65 (bs : List Bool) (len : bs.length = 49) :
    13197*(8192:Int)^49 ≤ signed bs magnitude := by
  refine Int.le_trans ?_ (lowerMoment bs (by omega))
  rw [len]
  decide +kernel

#print axioms lower44
#print axioms lower65
end LatticePost.Completion
