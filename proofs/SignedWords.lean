import WordCounts

/-! Reflect each negatively signed low digit. Then pair the unsigned sum
    with its reflection to obtain the endpoint first-moment bound. -/
namespace LatticePost.Completion
open scoped Lean.Grind
set_option maxHeartbeats 900000

theorem sumAdd (n : Nat) (f g : Nat → Int) :
    sumN (fun i => f i + g i) n = sumN f n + sumN g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN,sumN,sumN,ih]; omega

theorem sumConstant (n : Nat) (x : Int) : sumN (fun _ => x) n = n*x := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,ih,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]

theorem sumLE (n : Nat) (f g : Nat → Int) (le : ∀ i < n, f i ≤ g i) :
    sumN f n ≤ sumN g n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [sumN,sumN]
    exact Int.add_le_add (ih fun i h => le i (by omega)) (le n (by omega))

theorem cubeAdd {b : Nat} (t : Nat) (f g : Nat → Int) :
    cubeN b t (fun s => f s + g s) = cubeN b t f + cubeN b t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    rw [cubeN,cubeN,cubeN]
    simp only [sumAdd]
    exact ih _ _

theorem cubeConstant {b : Nat} (t : Nat) (x : Int) :
    cubeN b t (fun _ => x) = x*(b : Int)^t := by
  induction t generalizing x with
  | zero => simp [cubeN]
  | succ t ih =>
    rw [cubeN]
    simp only [sumConstant,ih,Int.pow_succ]
    ac_rfl

theorem cubeLE {b : Nat} (t : Nat) (f g : Nat → Int)
    (le : ∀ s, s ≤ (b-1)*t → f s ≤ g s) :
    cubeN b t f ≤ cubeN b t g := by
  induction t generalizing f g with
  | zero => exact le 0 (by omega)
  | succ t ih =>
    rw [cubeN,cubeN]
    apply ih
    intro s bound
    apply sumLE
    intro i lt
    apply le
    rw [Nat.mul_succ]
    omega

theorem sumFirst (n : Nat) (f : Nat → Int) :
    sumN f (n+1) = f 0 + sumN (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [sumN,ih,sumN]
    omega

theorem sumReverse (n : Nat) (f : Int → Int) :
    sumN (fun i => f i) n = sumN (fun i => f ((n : Int)-1-i)) n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sumN,ih,sumFirst]
    simp only [Int.natCast_add,Int.natCast_one,Int.add_sub_cancel,Int.natCast_zero,Int.sub_zero,
      show ∀ i : Nat, (n : Int)-(i+1) = n-1-i by intros; omega,Int.add_comm]

theorem cubeReverse (t : Nat) (f : Int → Int) :
    cube t (fun s => f s) = cube t (fun s => f (8191*t-s)) := by
  unfold cube
  induction t generalizing f with
  | zero => simp [cubeN]
  | succ t ih =>
    rw [cubeN,cubeN]
    have h := ih (fun x => sumN (fun i => f (x+i)) 8192)
    simp only [Int.natCast_add,Int.natCast_one]
    refine h.trans ?_
    apply congrArg (cubeN 8192 t)
    funext s
    refine (sumReverse 8192 (fun z => f (8191*t-s+z))).trans ?_
    apply congrArg (fun u => sumN u 8192)
    funext i
    apply congrArg f
    omega

/-- true denotes negation of a uniform low digit i-4095. -/
def signedN (b : Nat) : List Bool → (Int → Int) → Int
  | [], f => f 0
  | neg::rest, f => signedN b rest (fun s =>
      sumN (fun i => f (s + if neg then 4095-(i : Int) else (i : Int)-4095)) b)

abbrev signed := signedN 8192

def shift : List Bool → Nat
  | [] => 0
  | neg::rest => shift rest + if neg then 4096 else 4095

theorem shiftBounds (bs : List Bool) :
    4095*bs.length ≤ shift bs ∧ shift bs ≤ 4096*bs.length := by
  induction bs with
  | nil => simp [shift]
  | cons neg rest ih => rw [shift,List.length_cons]; split <;> omega

theorem signedEq (bs : List Bool) (f : Int → Int) :
    signed bs f = cube bs.length (fun s => f ((s : Int)-shift bs)) := by
  unfold signed cube
  induction bs generalizing f with
  | nil => simp [signedN,shift,cubeN]
  | cons neg rest ih =>
    rw [signedN,ih,List.length_cons,cubeN,shift]
    apply congrArg (cubeN 8192 rest.length)
    funext s
    cases neg
    · apply congrArg (fun u => sumN u 8192)
      funext i
      apply congrArg f
      simp only [Bool.false_eq_true,if_false]
      omega
    · refine (sumReverse 8192 (fun z => f (s-shift rest + (4095-z)))).trans ?_
      apply congrArg (fun u => sumN u 8192)
      funext i
      apply congrArg f
      simp only [if_true]
      omega

def magnitude (z : Int) : Int := z.natAbs
def shortfall (t : Nat) (s : Int) : Int := (4095*(t : Int)-s).toNat

theorem pairBound (t d : Nat) (lo : 4095*t ≤ d) (hi : d ≤ 4096*t) (s : Int) :
    magnitude (s-d) + magnitude (8191*t-s-d) ≤
      t + ((shortfall t s + shortfall t s) +
        (shortfall t (8191*t-s) + shortfall t (8191*t-s))) := by
  unfold magnitude shortfall
  omega

theorem shortfallEq (t : Nat) (pos : 0 < t) :
    cube t (fun s => shortfall t s) = boxes t (t+1) (4095*t-1) := by
  rw [slack]
  apply congrArg (cube t)
  funext s
  unfold shortfall
  omega

theorem signedMoment (bs : List Bool) (pos : 0 < bs.length) :
    2*signed bs magnitude ≤ moment bs.length := by
  let t := bs.length
  let f : Int → Int := fun s => magnitude (s-shift bs)
  let g := shortfall t
  have h := cubeLE (b := 8192) t
    (fun s => f s + f (8191*t-s))
    (fun s => t + ((g s+g s) + (g (8191*t-s)+g (8191*t-s))))
    (fun s _ => pairBound t _ (shiftBounds bs).1 (shiftBounds bs).2 s)
  rw [cubeAdd,cubeAdd,cubeConstant,cubeAdd,cubeAdd,cubeAdd] at h
  have sym := cubeReverse t f
  have sym' := cubeReverse t g
  unfold cube at sym sym'
  rw [← sym,← sym'] at h
  have m : cubeN 8192 t (fun s => g s) = _ := shortfallEq t pos
  rw [show ((8192 : Nat) : Int) = 8192 by rfl] at h
  rw [m] at h
  have e : signed bs magnitude = cubeN 8192 t (fun s => f s) := signedEq bs _
  rw [e,moment]
  change _ ≤ (t : Int)*8192^t + 4*boxes t (t+1) (4095*t-1)
  omega

def tailEvent (γ : Nat) (v : Int) : Int := if γ ≤ v.natAbs then 1 else 0
def bottom (x : Nat) (v : Int) : Int := if v ≤ x then 1 else 0

theorem tailPair (t d γ : Nat) (lo : 4095*t ≤ d) (hi : d ≤ 4096*t) (s : Int) :
    tailEvent γ (s-d) ≤ bottom (4096*t-γ) s + bottom (4096*t-γ) (8191*t-s) := by
  unfold tailEvent bottom
  split <;> split <;> split <;> omega

theorem bottomEq (t x : Nat) :
    cube t (fun s => bottom x s) = boxes t t x := by
  rw [cdf]
  apply congrArg (cube t)
  funext s
  simp [bottom]

theorem signedTail (bs : List Bool) (γ : Nat) :
    signed bs (tailEvent γ) ≤ 2*boxes bs.length bs.length (4096*bs.length-γ) := by
  let t := bs.length
  let g := bottom (4096*t-γ)
  have h := cubeLE (b := 8192) t (fun s => tailEvent γ (s-shift bs))
    (fun s => g s + g (8191*t-s))
    (fun s _ => tailPair t _ γ (shiftBounds bs).1 (shiftBounds bs).2 s)
  rw [cubeAdd] at h
  have sym := cubeReverse t g
  unfold cube at sym
  rw [← sym] at h
  have m : cubeN 8192 t (fun s => g s) = _ := bottomEq t _
  rw [m] at h
  rw [signedEq,Int.two_mul]
  exact h

theorem impossibleTail (bs : List Bool) (γ : Nat) (big : 4096*bs.length < γ) :
    signed bs (tailEvent γ) ≤ 0 := by
  rw [signedEq]
  have h := cubeLE (b := 8192) bs.length (fun s => tailEvent γ (s-shift bs))
    (fun _ => 0) (by
      intro s hs
      have := shiftBounds bs
      dsimp only [tailEvent]
      split <;> omega)
  rw [cubeConstant,Int.zero_mul] at h
  exact h

theorem bounds44 (bs : List Bool) (len : bs.length = 39) :
    signed bs magnitude < 11799*8192^39 ∧
    10^11*signed bs (tailEvent 95232) < 8192^39 := by
  have m := signedMoment bs (by omega)
  have p := signedTail bs 95232
  rw [len] at m p
  have l := mean44.2
  have u := tail44.2
  change signed bs (tailEvent 95232) ≤ 2*boxes 39 39 (39*4096-95232) at p
  omega

theorem bounds65 (bs : List Bool) (len : bs.length = 49) :
    signed bs magnitude < 13222*8192^49 ∧
    signed bs (tailEvent 261888) ≤ 0 := by
  have m := signedMoment bs (by omega)
  rw [len] at m
  have l := mean65.2
  exact ⟨by omega,impossibleTail bs _ (by omega)⟩

#print axioms cubeReverse
#print axioms signedEq
#print axioms signedMoment
#print axioms signedTail
#print axioms bounds44
#print axioms bounds65
end LatticePost.Completion
