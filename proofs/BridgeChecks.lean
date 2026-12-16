import SeedBridge

/-! Exact checks for the separate seed and expansion interface. -/
namespace LatticePost.Bridge.Checks
open PointMass
noncomputable section

def two : Space Bool 2 := ⟨[false,true],rfl,by decide,by decide⟩

def prior : Client Bool Bool Bool 1 1 :=
  .expand false fun y => .read true fun _ => .stop (some (true,y))

def again : Client Bool Bool Bool 2 1 :=
  .read false fun s => .expand s fun y => .read false fun t =>
    if t = s then .stop (some (false,y)) else .stop none

def different : Client Bool Bool Bool 2 1 :=
  .read false fun _ => .read true fun t => .expand t fun y => .stop (some (true,y))

/-- Pre-expanding a seed attains the entire one-query error allowance. -/
theorem before :
    volume 2 2 1 1 = 8 ∧ wins two two false prior empty = 6 ∧
    wins two two true prior empty = 2 ∧ 6*2 = 2*2 + volume 2 2 1 1 * loss 1 1 := by
  simp [volume,wins,prior,two,total,accepted,put,lookup,empty,hit,loss]

/-- Reusing an input is harmless. Reusing its seed at a different
    input aborts half the simulated runs in this two-seed example. -/
theorem repeats :
    volume 2 2 2 1 = 32 ∧ wins two two false again empty = 32 ∧
    wins two two true again empty = 32 ∧ wins two two false different empty = 32 ∧
    wins two two true different empty = 16 := by
  simp [volume,wins,again,different,two,total,accepted,put,lookup,empty,hit]

theorem unread :
    wins two two false (.stop (q := 0) (f := 0) (some (false,false))) empty = 0 := by
  simp [wins,accepted,empty]

/-- Check large caps without unrolling the recursion. -/
theorem numerical :
    loss (2^64) (2^64) * 2^255 < 2^384 ∧
    loss (2^128) (2^128) * 2^127 < 2^384 ∧
    loss (2^128) (2^138) * 2^117 < 2^384 := by
  have check (q f b : Nat) (h : q*(2*f+(q-1))*2^b < 2*2^384) :
      loss q f * 2^b < 2^384 := by
    rw [← twiceLoss,Nat.mul_assoc] at h
    omega
  exact ⟨check _ _ _ (by decide +kernel),check _ _ _ (by decide +kernel),
    check _ _ _ (by decide +kernel)⟩

#print axioms before
#print axioms repeats
#print axioms unread
#print axioms numerical

end
end LatticePost.Bridge.Checks
