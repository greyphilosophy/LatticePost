import Selected
import Forking

/-!
Classical forking with the collision term outside the square root.
Take the positive excess for each fixed expansion before mixing.
A strategy can depend on the expansion. There is no independence
assumption between its success probability and the map's largest fiber.
-/
namespace LatticePost.Fork
open ClassicalGame PointMass ClassicalStep
open Classical
noncomputable section
open Transform Bounds Forgery
set_option exponentiation.threshold 30000

theorem excessSquare {x y c : Nat} (h : x^2 ≤ c + x*y) :
    (x-y)^2 ≤ c := by
  rw [Nat.pow_two] at h ⊢
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le x y))
  rw [Nat.mul_sub]
  omega

theorem outside {w u q n m k : Nat} (h : w^2*m ≤ q*(u*m + n*(w*k))) :
    (w*m - q*n*k)^2 ≤ q*u*m^2 := by
  apply excessSquare
  rw [Nat.mul_pow, Nat.pow_two m, ← Nat.mul_assoc (w^2)]
  apply Nat.le_trans (Nat.mul_le_mul_right m h)
  apply Nat.le_of_eq
  rw [Nat.mul_add,Nat.add_mul]
  ac_rfl

variable {X V Y Z : Type} {n m l : Nat}

/-- General forking lemma for a possibly many-to-one expansion.
    With M seeds and maximal fiber K, P(win) ≤ q K/M + √(q P(solve)). -/
theorem tightFork (hs : Space (Table X V) n) (vs : Space V m) (p : Tree X V Y)
    (tag : Table X V → Option X) (F : V → Z) (solved : Table X V → Table X V → Nat)
    (xs : Space X l) (q : Nat) (pos : 0 < n)
    (budget : ∀ h, (reads h p).length ≤ q) (named : Named p tag)
    (extract : Extracts p tag F solved) :
    (total hs.xs (won tag)*m - q*n*maxBucket vs F)^2 ≤ q*double hs solved*m^2 :=
  outside (peakFork hs vs p tag F solved xs q pos budget named extract)

/-- Average the additive terms even when the worst expansion and the
    most successful strategy occur in the same setting. -/
theorem mixExcess {A : Type} (xs : List A) (w u k : A → Nat) (q t m : Nat)
    (each : ∀ s, (w s*m - q*t*k s)^2 ≤ q*u s*m^2) :
    (total xs w*m - q*t*total xs k)^2 ≤ xs.length * (q*total xs u*m^2) := by
  let loss := fun s => w s*m - q*t*k s
  have one (s : A) : w s*m ≤ loss s + q*t*k s := by unfold loss; omega
  have le := monotone xs one
  rw [← scale,plus,← scaleL] at le
  have sub : total xs w*m - q*t*total xs k ≤ total xs loss := by omega
  apply Nat.le_trans (Nat.pow_le_pow_left sub 2)
  apply Nat.le_trans (squareSum xs loss)
  have sum := monotone xs each
  rw [← scale xs (fun s => q*u s),← scaleL] at sum
  exact Nat.mul_le_mul_left _ sum

variable {qH qS : Nat}

def bucket (f : Expand) := maxBucket seeds (imageOf f)
def peakCount (gs : List (Game qH qS)) :=
  total (settings gs) (fun s => bucket s.game.challenge)

theorem peakAverage (gs : List (Game qH qS)) :
    peakCount gs = (blocks.xs.length * tapes (512*qS)) *
      total gs (fun g => bucket g.challenge) := by
  rw [peakCount,settings,sumFlat,scaleL]
  apply eqSum
  intro g
  rw [sumFlat]
  simp only [sumMap,constant,tapesFor,rollSize,tapes,Nat.mul_assoc]

theorem tightFixed (s : Setting qH qS) :
    (successes s * 256^48 - (qH+1)*tableCount*bucket s.game.challenge)^2 ≤
      (qH+1)*solutions s*(256^48)^2 := by
  let p := fixedReader s.game s.a s.b s.cs
  let f := s.game.challenge
  apply tightFork tables seeds p (tag s.a s.b f p) (imageOf f) (solved s.a s.b f p)
    inputs (qH+1) tablePositive _ _ (extracts s.a s.b f p)
  · exact readBound s.a s.b _ _ _ _ id _ _ (fitProgram s.game s.a s.b dummy)
  · intro h x e
    obtain ⟨r,_,out,ix,_⟩ := fromTag s.a s.b f p h x e
    have support : Covers p := covered _ _ _ _
    exact ix ▸ support h r out

/-- For L settings, N tables and M seeds, divide by (L N M)².
    The resulting bound is (P_ST - Q E[p_max])₊² ≤ Q P_SIS. -/
theorem tightClassicalForking (gs : List (Game qH qS)) :
    (total gs targetCount*256^48 - (qH+1)*tableCount*peakCount gs)^2 ≤
      (settings gs).length * ((qH+1)*sisCount gs*(256^48)^2) := by
  rw [targetBridge]
  exact mixExcess (settings gs) successes solutions (fun s => bucket s.game.challenge)
    (qH+1) tableCount (256^48) tightFixed

/-- The tighter loss substituted into Theorem 3. The cap of one is
    retained. No randomness or balance assumption is imposed on F. -/
theorem tightSISForgery (gs : List (Game qH qS)) (pos : 0 < gs.length) :
    0 < (settings gs).length ∧ ∃ z : Nat,
      z ≤ (settings gs).length * tableCount ∧
      (z * 256^48 - (qH+1)*tableCount*peakCount gs)^2 ≤
        (settings gs).length * ((qH+1)*sisCount gs*(256^48)^2) ∧
      claimed (total gs honestCount * 8380417^1536 -
        (advantage gs + total gs collisionCount * 9^2816 + z * 9^2816))
        ((settings gs).length * tableCount * 9^2816) (charge (qH+1) (512*qS)) := by
  refine ⟨positive gs pos,total gs targetCount,cap gs,tightClassicalForking gs,?_⟩
  rw [← commonSize]
  exact classicalForgery gs pos

#print axioms tightFork
#print axioms mixExcess
#print axioms peakAverage
#print axioms tightFixed
#print axioms tightClassicalForking
#print axioms tightSISForgery

end
end LatticePost.Fork
