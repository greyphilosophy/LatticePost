import DirectBudget
import ForkChecks
import ForgeryChecks

/-! Exercise both full-table endpoints and the concrete strategy compiler. -/
namespace LatticePost.Direct
open Classical PointMass ClassicalGame Transform Bounds Forgery Fork Fork.Ideal
noncomputable section
set_option exponentiation.threshold 30000

namespace Checks

open Fork.Checks (bits tables2 allTables)

def toyJudge : Bool × Bool → Option (Bool × Bool) := some

def prior : Bridge.Plan Bool Bool Bool (Bool × Bool) 1 1 :=
  .expand false fun y => .read true fun _ => .stop (some (true,y))

/-- All 16 full-table pairs. The seed success is 12/16. The labeled
    oracle uses 4 tables times 8 padded draws and succeeds on 8/32. -/
theorem tightExample :
    Bridge.count tables2 tables2 Bridge.empty (Bridge.project toyJudge prior) = 12 ∧
    Bridge.directCount toyJudge bits bits Bool.not tables2 prior = 8 ∧
    12*32*2 = 16*(8*2+32*Bridge.loss 1 1) := by
  simp [Bridge.count,Bridge.project,Bridge.eval,Bridge.directCount,Bridge.direct,
    Bridge.checkJ,Bridge.seen,Bridge.known,Bridge.cover,Bridge.empty,Bridge.mark,
    Bridge.hit,Bridge.lookup,Bridge.put,Bridge.volume,Bridge.loss,bit,prior,toyJudge,
    bits,tables2,allTables,total,id]

def twice : Bridge.Plan Bool Bool Bool (Bool × Bool) 2 1 :=
  .read true fun s => .expand s fun y => .read true fun t =>
    if s = t then .stop (some (true,y)) else .stop none

/-- A repeated read under a nonidentity labeling always succeeds.
    A judge that rejects the same witness must count no successes. -/
theorem repeated :
    Bridge.directCount toyJudge bits bits Bool.not tables2 twice = 128 ∧
    Bridge.directCount (fun _ => none) bits bits Bool.not tables2 twice = 0 := by
  simp [Bridge.directCount,Bridge.direct,Bridge.checkJ,Bridge.seen,Bridge.empty,
    Bridge.hit,Bridge.lookup,Bridge.put,Bridge.volume,bit,twice,toyJudge,
    bits,tables2,allTables,total]

def adaptive (d : DigestFn) (m : Frame) (ask : Nat → Option Signature → Input)
    (next : Seeds → Output → Submission) : Restricted 1 1 514 where
  digest _ _ := d
  strategy _ _ := .sign m fun i o =>
    .query (ask i o) fun v => .expand v fun y => .submit (next v y)

/-- One signature including all retries, an adaptive query and expansion,
    and a submitted signature. Verification costs the second base query. -/
theorem roundTrip (g : Map49) (d : DigestFn) (m : Frame)
    (ask : Nat → Option Signature → Input) (next : Seeds → Output → Submission)
    (a : Matrix) (b : Relation) (cs : Coins) (h : Oracle) :
    let r := adaptive d m ask next
    let old := Forgery.Checks.adaptive (expansion g) d m ask (fun v => next v (g v))
    score a b g h (fun _ => false) (solver r a b cs) =
      won (tag a b (expansion g) (fixedReader old a b cs)) h ∧
    Bridge.loss 2 514 = 1029 := by
  exact ⟨solverEq (adaptive d m ask next) a b cs g h,rfl⟩

/-- Both published query caps can cover an equal number of outside
    expansion requests, all retry reservations and the final expansion. -/
theorem capacity :
    2^64+512*2^64+1 ≤ 2^74 ∧ 2^128+512*2^128+1 ≤ 2^138 ∧
    2*724481*1*256*(6+6) = 4451211264 ∧ 8380417/32 = 261888 ∧
    2*42*1*256*(6+6) < 8380417/32 := by decide +kernel

#print axioms tightExample
#print axioms repeated
#print axioms roundTrip
#print axioms capacity

end Checks
end
end LatticePost.Direct
