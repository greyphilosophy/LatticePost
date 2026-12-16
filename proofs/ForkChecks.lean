import Forking
import IdealExpansion

/-! Small classical checks. Both tables are functions, so repeated
    reads must stay consistent. The replay point is chosen adaptively. -/
namespace LatticePost.Fork
open ClassicalGame PointMass ClassicalStep
open Classical
noncomputable section
open Transform Bounds Forgery
set_option exponentiation.threshold 30000

namespace Checks

abbrev Toy := Tree Bool Bool (Option Bool)
def allTables : List (Bool → Bool) := [fun _ => false,id,Bool.not,fun _ => true]

def tables2 : Space (Bool → Bool) 4 where
  xs := allTables
  size := rfl
  once := by
    simp only [allTables,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or]
    simp only [funext_iff,Bool.forall_bool]
    decide
  all h := by
    simp only [allTables,List.mem_cons,List.not_mem_nil,funext_iff,Bool.forall_bool]
    cases h true <;> cases h false <;> decide

def bits : Space Bool 2 := ⟨[false,true],rfl,by decide,by decide⟩

/-- A win on the first query if false. Otherwise return to the second
    point at verification and win there only when its reply is true. -/
def adaptive : Toy := .ask false fun first =>
  if first then .ask true fun v => .ask true fun w =>
    .stop (if v && w then some true else none)
  else .stop (some false)

def tag2 (h : Bool → Bool) := run h adaptive

theorem named : Named adaptive tag2 := by
  intro h x
  cases e : h false <;> cases d : h true <;> cases x <;>
    simp [tag2,run,reads,adaptive,e,d]

/-- Keeping the later verification read in the prefix would make this
    test fail. The decision to reach the second point is preserved. -/
theorem repeated :
    let h : Bool → Bool := fun _ => true
    let g : Bool → Bool := fun _ => false
    prior h true adaptive = [false] ∧
    reads (replay adaptive true h g) adaptive = [false,true,true] ∧
    tag2 h = some true ∧ tag2 (replay adaptive true h g) = none := by
  simp [prior,reads,replay,paste,tag2,run,adaptive]

/-- Three of four first runs win. Six of sixteen ordered pairs yield
    two wins at the selected point. Each such pair repeats its reply. -/
theorem exactCounts :
    total tables2.xs (won tag2) = 3 ∧ joint tables2 adaptive tag2 bits = 6 ∧
    total bits.xs (badAt tables2 adaptive id) = 12 := by
  simp [total,tables2,allTables,bits,won,tag2,adaptive,run,bit,joint,hit,completions,
    replay,paste,prior,badAt,visits,reads,collide]

theorem selectedBias (h g : Bool → Bool) (x : Bool) (first : tag2 h = some x)
    (second : tag2 (replay adaptive x h g) = some x) : h x = g x := by
  cases x <;> cases e : h false <;> cases d : h true <;> cases t : g false <;> cases u : g true <;>
    simp [tag2,run,adaptive,e,d,t,u,replay,paste,prior] at *

theorem expansionCounts :
    pairsEqual bits id = 2 ∧ pairsEqual bits (fun _ => false) = 4 ∧
    (Ideal.words 3 2).length = 12 := by
  simp [pairsEqual,bits,total,collide,bit,Ideal.count,Ideal.choose]

#print axioms named
#print axioms repeated
#print axioms exactCounts
#print axioms selectedBias
#print axioms expansionCounts

end Checks

end
end LatticePost.Fork
