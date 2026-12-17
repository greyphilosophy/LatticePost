import Tapes

/-!
Section 8. Average over a single shared choice of expanded matrix,
auxiliary functions, strategy coins and all signing draws. Only the
base challenge table has a separately sampled suffix on replay.
-/
namespace LatticePost.Fork
open ClassicalGame PointMass ClassicalStep
open Classical
noncomputable section
open Transform Bounds Forgery
set_option exponentiation.threshold 30000

variable {qH qS : Nat}

structure Setting (qH qS : Nat) where
  game : Game qH qS
  a : Matrix
  b : Relation
  cs : Coins

def settings (gs : List (Game qH qS)) : List (Setting qH qS) :=
  gs.flatMap fun g => blocks.xs.flatMap fun ab =>
    (tapesFor qS).map fun cs => ⟨g,ab.1,ab.2,cs⟩

def successes (s : Setting qH qS) :=
  wins s.a s.b s.game.challenge (fixedReader s.game s.a s.b s.cs)

def solutions (s : Setting qH qS) :=
  forks s.a s.b s.game.challenge (fixedReader s.game s.a s.b s.cs)

def sisCount (gs : List (Game qH qS)) := total (settings gs) solutions
def pairCount (gs : List (Game qH qS)) :=
  total (settings gs) (fun s => collisions s.game.challenge)

theorem settingsSize (gs : List (Game qH qS)) :
    (settings gs).length = gs.length * (blocks.xs.length * tapes (512*qS)) := by
  simp only [settings,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat,
    tapesFor,rollSize,tapes]

theorem targetBridge (gs : List (Game qH qS)) :
    total gs targetCount = total (settings gs) successes := by
  rw [settings,sumFlat]
  apply eqSum
  intro g
  rw [targetCount,sumFlat]
  apply eqSum
  intro ab
  rw [sumMap]
  exact bridge g ab.1 ab.2

/-- No bias in the choice of expansion function. The counts for each
    fixed map have the same repetition factor. -/
theorem pairAverage (gs : List (Game qH qS)) :
    pairCount gs = (blocks.xs.length * tapes (512*qS)) *
      total gs (fun g => collisions g.challenge) := by
  rw [pairCount,settings,sumFlat,scaleL]
  apply eqSum
  intro g
  rw [sumFlat]
  simp only [sumMap,constant,tapesFor,rollSize,tapes,Nat.mul_assoc]

theorem commonSize (gs : List (Game qH qS)) :
    trials gs * 8380417^1536 = (settings gs).length * tableCount * 9^2816 := by
  rw [commonDenominator,settingsSize,(tuples 2816 9).size]
  have e (a b c d : Nat) : a*(b*(c*d)) = a*(b*d)*c := by ac_rfl
  rw [e]

theorem positive (gs : List (Game qH qS)) (pos : 0 < gs.length) :
    0 < (settings gs).length := by
  have h := (classicalForgery gs pos).1
  rw [commonSize] at h
  exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right h)

/-- The cap of one in the probability statement, including parameters
    where the second-moment estimate would exceed it. -/
theorem cap (gs : List (Game qH qS)) :
    total gs targetCount ≤ (settings gs).length * tableCount := by
  rw [targetBridge]
  apply boundSum
  intro s
  unfold successes wins
  apply Nat.le_trans (boundSum _ _ 1 (fun h => by unfold won bit; split <;> decide))
  rw [tables.size,Nat.mul_one]
  exact Nat.le_refl _

private theorem mix {A : Type} (xs : List A) (w u k : A → Nat) (q t m : Nat)
    (each : ∀ s, (w s)^2 * m^2 ≤ q * (u s * m^2 + q*t^2*k s)) :
    (total xs w)^2 * m^2 ≤ xs.length * (q * (total xs u * m^2 + q*t^2*total xs k)) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (squareSum xs w))
  rw [Nat.mul_assoc,scale]
  have h := monotone xs each
  rw [← scaleL,plus,← scale xs u,← scaleL] at h
  exact Nat.mul_le_mul_left _ h

/-- Write L for the number of settings, T for the number of base
    tables and M for the number of seeds. Divide by L² T² M² to read
    this as P_ST² ≤ Q P_SIS + Q² κ. -/
theorem classicalForking (gs : List (Game qH qS)) :
    (total gs targetCount)^2 * (256^48)^2 ≤ (settings gs).length *
      ((qH+1) * (sisCount gs * (256^48)^2 + (qH+1)*tableCount^2*pairCount gs)) := by
  rw [targetBridge]
  exact mix (settings gs) successes solutions (fun s => collisions s.game.challenge)
    (qH+1) tableCount (256^48) (fun s => fixedBound s.game s.a s.b s.cs)

/-- Section 8 substituted into Theorem 3. The witness z represents the
    permitted loss in units of 1/(L T). Neither self-target hardness nor
    an unproved bound on its success appears in the hypotheses. -/
theorem classicalSISForgery (gs : List (Game qH qS)) (pos : 0 < gs.length) :
    0 < (settings gs).length ∧ ∃ z : Nat,
      z ≤ (settings gs).length * tableCount ∧
      z^2 * (256^48)^2 ≤ (settings gs).length *
        ((qH+1) * (sisCount gs * (256^48)^2 + (qH+1)*tableCount^2*pairCount gs)) ∧
      claimed (total gs honestCount * 8380417^1536 -
        (advantage gs + total gs collisionCount * 9^2816 + z * 9^2816))
        ((settings gs).length * tableCount * 9^2816) (charge (qH+1) (512*qS)) := by
  refine ⟨positive gs pos,total gs targetCount,cap gs,classicalForking gs,?_⟩
  rw [← commonSize]
  exact classicalForgery gs pos

#print axioms targetBridge
#print axioms pairAverage
#print axioms commonSize
#print axioms cap
#print axioms classicalForking
#print axioms classicalSISForgery

end
end LatticePost.Fork
